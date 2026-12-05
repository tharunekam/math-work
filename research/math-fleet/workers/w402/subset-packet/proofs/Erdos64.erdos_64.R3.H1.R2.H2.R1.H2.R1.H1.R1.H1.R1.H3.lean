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

def automaticResidual (idx pivot j : ℕ) (old : Array (List ℕ)) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  let get := fun u => old[u]?.getD []
  let residual := fun _ : Unit =>
    if bits%2 = 0 then neighborResidual idx pivot j get (5+8*(bits/2))
    else if bits%4 = 1 then neighborResidual idx pivot j get (1+8*(bits/4))
    else neighborResidual idx pivot j get (7+8*(bits/4))
  if (get j).isEmpty || old.size < 8 then residual ()
  else
    match findClosingPath old (closingLayers old j 6) j 6 pivot [pivot] with
    | some path => ((.ring pivot j path,.ordinary .none),bits)
    | none =>
      if old.size < 16 then residual ()
      else
        match findClosingPath old (closingLayers old j 14) j 14 pivot [pivot] with
        | some path => ((.ring pivot j path,.ordinary .none),bits)
        | none => residual ()

def automaticActions (idx pivot : ℕ) (old : Array (List ℕ)) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::automaticActions idx pivot old seen count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some act => act::automaticActions idx pivot old seen count (j+1) bits
      | none =>
        let (act,rest) := automaticResidual idx pivot j old bits
        act::automaticActions idx pivot old seen count (j+1) rest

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
  let actions := automaticActions idx pivot old seen
    (n+(if n < bound then 1 else 0)) 0 rest
  (⟨n,unpackEdges mask n,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end Erdos64BoundedCycles

namespace Erdos64BoundedCycles.LocalDistance4

open SimpleGraph

private def rowBlocks : Array (ℕ × ℕ) := #[
  (0x917572b5c3c7b19e823a63c5cc9b7,0xb0000093118f1c6f3283e87000144d1f348257ad4f9e15af4c0732e737bed94a6eb502c62299f3170b2000013a2ee954613e0001362929500f697368b2654a000056d2cfe224ca3f7942b32d1cb84cce5d4945fdd4e5312d),
  (0x86c183c7499a3578f219a3468d267,0x1fe78371542b119c696018dce57226b00c6e72b9264a63d2d50b808a914c7a5aa1701187d22786424fdd9159da72254776456769c946d9d878350c0455923878a9ef1c62399899c028d2f7d464ad940911b282553650b806ca28ec797f24),
  (0x99b93232860cc74ca4a9d5b51ac87,0x228001050b5c950cc76610001030c1aee00081865b51649872231fa4a92231fa4c4c1443a60a562cb6a111800056c2da80c4ca4a851932aed60381e9a77504a01dd4261522f9a8914900009114d885e937d49476ef6c6abd728d1a22e4dfe5099211),
  (0x55193374e86d5f6d6e1d442129181f738,0x1000042a0b5cc0010a83308e049c4e0000048a09c91ae06000a26080010782451176aa844c000296116b8d80029628001068308980005330898000518c25330da2800105830898000508b64028d41000209040000295d9ed3c9a10001038306bb80020705c025d45000205061130000a56bb146893228047aa1000052a6d8a33c993c085c92247ccadc664c365222459cd4d7018002b608001070a455b50309),
  (0x369d3ad60c1eac6b0619d508dc457,0x10544e824ca41904852968a54c8880a5a295324ab68251f6a9572d77481a5cce8b87409089684609951f1f6924ca9b6322e5e53d48bdf4058ef8313acafe8b5505752a30fb7a0087c96649009c96649013602b7fb1994815c0d99fa350468220),
  (0x6082c12b352927302e262b302e1c201c8,0xa1173fc00091868938b871249000009086708b9ff00026c5613ad48ca9000014b2a6000052c22e7f80012e2000026466a304c45332e31207df4a49c0b967606726db2474ae99a89f508c90e6fd4850ca548dfa90a194d50eb215912e50eb2159253dfa66e1b4a8dbf4cdc369ba89d008fd44e809aa2740),
  (0x332b33191f6a2629215a8c2a321a26388,0xaf30a18bb4ae61b6123e829264e75d1a0739a2a614442dd934a680002799cb00004f2a0a2d84a11a0c6159164c8e0054cb0160c92493ddc001023377e633cb294df06bb780029670c00086652ece8cd269adb568fdf487631c7b505f9adaf682b278f5d90940f4a84465148),
  (0x95e79be9747d4ca848d1f7f17b2a7,0x1312d590c371461f07142230000adb1c223681263e691902466b80c00154c4bcd2e0e193c560389c392c2a846b7ca22318d177121c62d5ec6484b86adceff324462454b089800052d2170d5b9dfe6488c48d2cdb28d05a96f3fdb11d467c6b68d6701b5dce8c7b0133cea04502cea0a100010182c8cea142000201068569de8a100010f0bdd1878001262ef3cb892417e481232),
  (0x7eb664a6b7e1c495ea1cbc941bc07,0xf1f474b94538198dc807daaf402780000ddc0be12392020001cd044f638b9a409724e3ddfc790507e000e48320cec74b1211084052d534d90ec3112acf652b251d42289116d5010efa83f9671533000012628d111b2e9c905c47cd221e6952c8820cfc5c4463156151b96948cd8c00004922e1ab72af688c9a9122abd2473dd14f66a558c24cb3b54998889326e9ae5946bcc4),
  (0x6cf9a3b7eada3c862c99e42ad53c7,0x2659d7c077dc223f0df0731bde24c671c267ea12f926f446c0b7af3113e48f9467f9e5131999fe4232911eca6da102bc94257338449d74451d9811ca0f98b7946e04eca0977edf4263847c91247f52c5592355db6dcd2a92865a5c05fa11),
  (0x2b2b2e3963393a2b4f243f525a5a87698,0x29cb3276d9952ec282a1a938cdd0d299e663d8003e8fd94131ac001ec56f6b8007b19d9420000f2276b88d100007e4db191124735ea400b2a3e0e001f4d91a85f9d30407b3a8100007f85891f2482820007e85dd59b853e908c208001f617d8a692a9f220000f90b0690488fbc9c44a3260000a25000004c886828e6effb48c51a3000052ae3bc82efef136a51),
  (0x3f437e70b7aac72b294757585b2e43268,0x98d6000f98330781140c7b0007c416782000080c1634c00203058f6000f782f098d300080410000f68343834cba8800021e16358003d60b1a1800498b1a18004942c5ab8e931a60010d080007a4140000244400009184bf2ce4942c2c6b00079c100000a563430009658d0c002421304cc5ed992ecc9dcb6548b32772d998d3000828582c86d1357265c0040c302d908092931b6001010cdd993b74ca6ae4cb8008711761415154ac7f984a60732d980068e04d905a281b641c24),
  (0x3d24344e419625291426212b2f3634328,0x100001249828eb12114a6bc5980002145a43a89af8c2e0020c5ef561d24000081110d68d2529b16d7c61f70014ad7c6170010ca828799ecce18f2f8ca023f4f92b3325412ebf1a84852fc6a12262fd31653248355c42b752a514ccc94770e65d932040947ca9326408128f9),
  (0xb0404a47161534373e5c6a29302149398,0x52000029654c0000a58ad8e001e4669c91885012d218ca7752d3cf0d8651500e7bb1ae9989332e2206cc38a957cf69246c83c08e03050100081417f84e10100080c178b80000804178a9522000004e8800043c220db6a323000056c8000026c453a1b8950825e60ccca88825e5cecc1f19484a80400275d213cccf33000012ca9df3b4),
  (0x5e892fa72f34628d512e9dc0973950458,0x96c94718009285061b33e8ca958d180045c2c681800538cc50fd4f485323e136c5ff4a965388e0022616b1729c78e0028c5af1941dde4fcc705a2775df2a5d272ae8f51196d64a39c00488c0e1b1952cad928e30012cb1f08b7b00096452fefbc3d3322d8c00259186c63cb21da1fa9115a6128b8007a860d8b8007a8591180045363a5a89128e001ab405b1c0035680b2230008d8c003104035db75c91416c7000f10bd6c7000f10ad98006ab01125420000fe2f2ac7d1456c7000fa32772e7649200007b11865ab732),
  (0x241405e3f1f924904c0689cea403db4dc36b9,0x12ae141a72f2f186a44930896ac81adb25953637b0c11005c824f118d9f22c918842bb4259b37c12889710d7491eafbe64e252dfb06737c631b49145446c1cf9662ba8a48ce02b82f019e040001f5058d6000fa820001f68178263460011182300c2d064460011083180062f807c1f23d4400004ac2f8300012b0b2230008f863000c5d00800012d0ce2b34a53c0000a251f018000a084416c9471800948400011d0a83443676094a6c6e180052b1a060014af831a360014e2c681800538adac947380093858d180046c2c68180050c2c305100699),
  (0x74cd8cdad3aee47ebddbc7cad7bb7,0x5d91d4d7e77c0460001cf05caa04103788f364825000008785e7192f3210000226160ea54671afa4400004889ca467d271c94c2000965d6420c05bd8a228d100002498c8d5e077022331a331b84fb6a27a631c64aa0e27225ee036afe248224e00b2cbd5429310c390d66b1dd32a355279128a427473c49e0e449a29ebc07d4044),
  (0x84bdb4084550225b52a3b7ef98b07,0x274c8fe0d50fa0f318e13294bdbc9121bd639b7a114b9cd9f473070398ab9cac440a78bd8a3160a08720f1d0a4712c922a03fa989ec94c10004d8bed5db4c77a54c10004c8dcb3c622b7f322b8eba92563445e651da46f3b9398b091f7e1b204f8633541cd50baa4864cc532dc72),
  (0xb084f29330c92354a942046660427,0x44000009d1000013b0aba5492549a34d76b1c9838a52112cc21d5ea82000275729d4c64cbaa9107e1d56a999dc98c89984aaea6264bfb04c91a6e0b1704916e42704c4272529820009e5b21d3ea9820009a65c98bc9),
  (0x59853c4b46586c2c2c2f54303a0f0a1c8,0x1312080025c6eee62abdff2844600015b2000012a2f366422effd788c6330777d86af18d1324c660eefafab931a53872f03b78adc146000024961b5650f59b288b26f9170012afae7f3d68497c8c68ba6f99c32284537cce19241bf75f70295020002957a9a3dc7f85cc754ba3fa6391ed0e2775e1d82337c278b8d06ac),
  (0x574f4626233a341e497133286f8a4e568,0x4d5cd8b8008b1807c5e8129b1ab000891a47c5e8132d98006bf804ee23a43af8bcc254af8bcc2663d8003e8b765080003d8c0bb288f3550d29be2e001f990d67c2531ac001e95bdae001e951fa7d05958c0affd980f35a04a7568100007d604000719014c039a756820000fa408000e2e021000004110254ead08c000011f08a2b268b22904001210beb22b75f1a4),
  (0x6c404e4b472e417b74e1b2298d4a24448,0x14b29e000052abaf92a0e6d4caa329ebe3075f59514525139f099b16a8933b8a381e0d4212be83a391703705265e0b3597230000e8e02705e0c7b0007ac163c200004742c68c0023a163d8003d20bc4431a30008d840003ce0f0a0d350a4c6830009e40001190b1ac001e5058d060013a2c68300099858a0daea696346001170800078c1800004d8800009884d4dee897c84f31b6cc000089858d6000ff0b1a0c0027458b750d2634600111097e68c12104ccd69998d1800468e0dc574),
  (0x2e7d4a4f69521431d2b5328609a27,0x1228752214531d4935680582549a8444669193e1f00014b193e0f00014ad96bec8e193d649cab5c47669d94264eca26358003c502b7b5c003c502db2bd29b1bc001e1815e7d879929b1bc001e081a67d879934e4a13272512725249288c3a),
  (0x2c7d91ba90c46d29b38fb67c1e1e14138,0x1588e676b54931a060014224000023446b8469e477299403000a669000c398028fcf5847d13d708c286001f8816500c00289a40030e200fb5033e9976ff2a3b4c00376c02ca0180052f792a757f1963ea32e0c7000fb40adec7000fb40ad98006ec80457780688f5c458d6000fac0bc4b24fcb36d6ab51b808160658400008d17c300011f0be0c6ec0023e17c3000114823788000116200008e858d18004742000089c15900002245f0c00046c2f831bb0008d85f0c00044a0aba57c18dd8004642c68c00232191a299ae8b1615122c584c4d43a8543a8),
  (0xe74a81449bae2930951994c9119f7,0x13d8de000f2e02f8000f2e02a28e6a6418003ca80b15770689c8300079301514c340d9a4aa888e20a5549f0300013cbe060002745ee1e56a0000134800009b1562c7624ee3412dd3335c46931822c812a1822c8132ae13498a08b184946825a5663022af6843a2af68),
  (0x6aa51221929a128c1e251c9409c4e890a62c9,0x366b641c0052b5f09ad9370014ab9b1c003db80c64b51c7c8386232dec7000f6a02c7b0007b50149b7255e261e56f638007b30163d8003d980d0adc9578987982064c400004bc2c6860012f0cca53c0000a2508a18f6000f5a02e0c578a94df0d8000a57c0600029400002997c0600028c5f06346c0028c5906000f5602f80c00051423749ab69b8aa5ac7b0007a701562dfe2646340c0028963d8003d280a8a63af80c00052be0c68d80052b20c001e8c055770bc98000090858d6000f42038b7b5c003d08098a41aa80200144d20000971a31bc001e7c0616a764a4c8af0880ccc8300079b016285e3e92a531a272599),
  (0x179384e5c40a013e7f4b359daea65282906c9,0x9ae001ef940100031aa0090400df2804da005f28098d6000fa2034402a4e534098d6000f9e020001f3c051809104bc904000104202000399c02980739060bcc84000103e020003994036000008a204bf0efb2d4898d06001362c000012908b4c5defddc923260c0026467000c638038fcedc01735de1152be0300014ac9830009e67000c628020000144d31db802e6bbc23484dc003e180c266001f0c05930600134ce0018c3007ca881d7c5f00ca2a4f000d16802d9e001a2d00593060013b3800630401ebf5357be922928a5c18e001efc056f638007bf015b3000d158021fb5e77619c44a3260000a25086358003de80bc319496cde50a62d8ca6b671c0052b66b641c0052b66b641c00532d7c26b64dc00532b9b1c003dd80d298ca4b66f2853191f018000a243c4359f5b250aa2),
  (0x895d4f53547c75865d5d464f555558158,0x13a600002b64c7073114551bc19c03b45f1a1ba1445e527152e7f96c108843e0c9ac8e943e22d12e6228aa3783597c261e350e2a98dab20332c79b1135c3000498b4b3566716fc89e438e892000012222a1d74d7376add9a73e2a56b860009643fcaf7478019dc44e490867cefdd3ec49bad4462e1085463bf74fb126eb5118b8421874ea46b9a58835222811578ac734b42e2d62536db8c05616e24d7a568a0e5074ed2c8f6c3a545e2b04e1d8179abf737abd04328c00),
  (0x4a8a2f543035272c35330c19152026268,0x1500001ea1688dabc2440000498b5c3000498800079843342628c923aaf026794a8400014a9f6a06ebc90e67348c1265bc9d3360525daa230a4f1373220c8bfce3a9286aa73e99f6e54caa73e99f6e630247c14137050b81656e8872bf1f89298e5deeb2),
  (0x53994d4b4850312c3037413f171e20208,0x121100c77b6a6641d9bb8be0300014af80c000532f2e6a6bf9df9cf4ab2334cefbba9877d42cf220f90fdced0f53b9d56305f4a1be24e0f64644d0e8e1e503543a73ed6336595e14bd2092caf0a5e909e389e387fc894e6c48d21388932b406005367a462a53406005367a463356a02b02ad408f32a9a0935954d0),
  (0x310a350525124d86cd0ab52651277,0x4bb46a5390c002321b18275b11100056c2da8f24d1200081c19b92a3b54cbbcbc4f53a6060a222231e0d26c510004f2d6fc7a825000009a447d906d65f3014d32859cc292170921ab2e07d992b69b2601a61a98a118693c2441d9ecb364),
  (0x4840483b6643373b45454cb81216622f8,0x10ae7671c70615672e30934c1891e73f544baa4208455f0403ae31cfcaa6028f93129a000124b2bfb5bd3180c12a20fe3520cdb376c2e33406f678e36222199fc1627c40624b8dbe1fcf4ed0f28a8fda94cee6f1eece2b71eef3ec28504731232842007d7c21003ec01003ea610801f69fc6588784231136605304c140800211060fa0008441f058400008e86838),
  (0x1424444529264e202a291b3e725a80378,0x1095515125b0a696000009b1509351250000099151a1cda99564ea02a94cafd05ee654200013ad96d9953f34d5ccee924cafc5ad36544bf16b4d989c7da138041192c2992645c00001250800012f0c835ba49149200001230907408a427ab95080002968800048432d2e0f07821208cea1813138b222),
  (0x59524356a9d82e2f654704c910a97,0x4c3cda176124e78c00099172b70493994000027935c231a4b4d096b2ae8160e650ea9479728231722ef819239cf6c1e454a959ed83c8a9842031000012e308e00012e229949087884d5ae78600052b9e180014cb8d6221898e5f97584845214c7660fcbaa24710f33aa59),
  (0x3c3a213b56525d8f8c688d3b4971444c8,0x8eebb656c8bec22504735f5197a4c6570a9a01330073460933202c400001cc404a8c12664080003ef02d11d196dd4822400000fb4089e83a1e7f2144400111c0c61200088e046029e83a1e7f2273c60004f38000048208808870bb193f11274c60004d2bcb5f494c865298a930c0025a174c60004eecb06098204506a31a83af05dcee3124698526c572726a5454ad92100052d0a149b15c9c9a9518c98c5bb5caff6ce2807410cbd7debbed491),
  (0x56edd44865cd9b449d3af6ad5cdf7,0x112ebd3b4a42490f5eaba26444462ce232ebdb1892d8c3f4d2e8f3d145428c3f4d2e8f3d14629d404789d40a6e53410c2e504843ac2e5048ac0d2004c960e12c35154a969d042f98373aeaa192271e11920b5bd60d4e797c06000295ee87302a278d11),
  (0x5f5d5b32a724ca6f72a436105f9a7,0x924accd0d8654b29e000052d12ccd0d8665c5716d82932605c010df79bd0a04a0685050100081859e1cbd242808004042e98823ec88893839bd3ab4946580002798cd6de7eb09e5000009a5d982b0125f2223b86db9ac368781467c27f9b277923c7ba2cc1c6270c54a7ba2cc1c6270c62a71a0),
  (0x501b543c42429cea484f482b3314393c8,0x363a9eacfd80f8464ad8c7033c080003ca0b1ac001e505e098d18004542a030991180044c27924a26446001110ce2bf49f018000a2518d6000fd0800023c486886ced92f831a360014ac6818005280007d858d1800468b1a060014cb0c14401d660000f90c0e1b1cb2cb1ac001ee114bfbf26f4c0001ea161c3638a594297f7e41e974ab8cacd4d73098a100007d1795656880003d88b973e24),
  (0xbb853e7143473653581e2129132284218,0x800004d2e78c0009b173d8d1e001362e78c0009c84eee553a000026458d06001322000026e19acd5b18d060013ca775273c60004d2e7b1a3c0026950bcf53040013ac95d9f12621cf180013e2c6d0a4000027950e77534ce78c0009b15589b9266f63478004eb243d37f166786f5748bdc24092ec277d8a664c6a48c50b7f5f34ba3080295f34b1ae8f200a5a585bfb27f97312),
  (0xe5215a9914fc4d5c9952b5cc17207,0x52c64c00014ac983000991a67fa5b3260c00279d125a8253d4abb804655ff10c0053465800026c5805a96924678000264635ec01a4a963260000a58cf00004f34af600d268cf00004d37211f6c65217fc520514d2103e8c4960b25638194a96e70efa95566327866e64cca0b78cb49e5dadad5779b28b062c),
  (0x3506126526932652bed5787abefa7,0x4c051514880009113dcd0b4a440004b36232304a725474119376b3d96b4c997ad12a5f8c912471db0f1653b03d5f5198c8039559d011e00000e2e026dcb4ad52040001e681186185b87c2209177987a60eddea214610801e481a6f30f4c1dbbd444c6830009d1a0600e4adcbc21fabf712464c18004d8c739874ef9bf8f10722),
  (0x9048610246f6689eb132652653247,0x255cd71e5fdea7de5c652c0a609f70a41e21094ca53100013e338a80009f1214495d4000014c8001b5c052269d69a4d120006d50130500f1d9a5304fe4b99a4a126104a514b708d975c6493614cb606d27c7c56092124e3ab59),
  (0x432582e9b2dda7656673c74c58377,0x10b77c62480003c20e0af5729594f54b5b8f074aab1a925cc734a0003ec23b5eaf15b2940007c86955eaf15b30001be404609d42457e99f244c34c10c4f2c931a0c0026458b1414ba152800004f23563805de0e67d96a368941e446b9e75767b0723198a1c96e3cd256f48da1237946b2d42b446011),
  (0x60bae99a7b54cf6796349e9528be7,0x27da58f4652a6de6eeda9f798000d21008000ebc0f01614473ebd26358003f60e443f26cc94c6b0007e4100000a244132ff56550dc9c6ed331ac001f5045983148c9ee98de3224dccc6860012a340001a2601060a264830009313dcf0f49920c002446c4666494c6b0007ac1000025946892a3b0ace34060015ac376b44d5d4e3430009589bb5a055aa60000f282325a968),
  (0x30363b276f3388e19bcfaa6a486384408,0x91784bde1952a6d766c3e05de4ef4ebe03221008ce80c8ad4080003db02c6b0007b6064460e2410600c8353d6429000034e402000383809c0c0f3cf8e4d22000024e163430009384000d37008000e0a02000048a08b4a42d843c9231ac001e981634300092858688589c7d62488b1a060014a0001e881000024616340c00284585bb1429e734f18c0001e781000024216340c00299615ad5089e247cc58d6000f340c27034cdc39d8728a6af4ba85a44b96d38c80000498c4ad69b796218062c6b00078e0400002944e069352ac2af51836938c799c5daa2),
  (0x7e89972b97dbbf58d5e3abed93a77,0xa3409241ed767c635aea6c485432d2e66619100001262c68600126361e0d622524c681800512835bf6eb5e396500c00294fa2132ae41c011857712d8b60844e0ded4d98d9f5cc61374157fd2270b5b1f4aafc91ec81857a6b9045230b4a1d0b2918c0006a680400071b01194ea080003e8883a3423e7b8d0245a0831aa64),
  (0x3c78ca9289aecd48852194c8cc257,0x2798a23a153b1626113db4e3050692d9a4ba8a8307497520000136200002621c917f755270800144d25b51b499254bc0d99c47248928a6cb5accf80bd23c8290992a482909937bb1e92788e9c92),
  (0xa44c243d6c527527345c303a174f49988,0x9d3000015b3a31b83000ad1e88f2b14e298a975911888ef722b170214791be05582508c000011e836094400004842c6830009e7063f27124c9830009a53aa07a076593060013b49e00012a3afd87ab0e984195196c923ae286dd94a54ae78600052d2b1436eca535cba43f292e4cb71dda8135508c20e988000097173cc0009719939e1800144a10d178ae7b1a1e0014ac68180052b1a060014cb0d009d),
  (0x3a2729a462552e539eb83a4d5b1e21588,0xb92d452ea2a908ce8885ca489c222172924000026a16340c0028c587ba1003c080bb93a74d94ca01800508a643d4f6b0d5d39403000a67e13e4527239f632da44a0e728060014bec4a2275bfcd089800053380006da8040001150b4693a296ea508980005120000144c0006d9804000113089cc9500f5727d1012ddb4e588c00008f118d291af11ca6102008d1510160db5e808c7aaa569587d9012918d018005534b253fc319),
  (0xfb250243c78bc07c650aeba853617,0x88000379402000088a0400004e88b5549c3000005332139c76144a74253ea0d8c66457fddab7227626c060a5302001349ebfd2d4c08004edb912d1302d4b483d803494252d3d827d30001b9a01000045a08c3aa88e06101246bdf0ff65b8e01000044e0c296b96f769),
  (0x495d6f9c612b2e67c78f8b76353522728,0x5a0f0400f8e02c8d0a2000025610000240817b9a6900001290b0f0400f8602e01d804a111800056c0006ff804000117c0a3045257db677f40200008ba04570921bd530ae12376da45acb3d847b990893d8d3c0025c676dcc2646529b9ec6e780053329b9ec6e780052cc800095196bb1a2f34a694dcf6373c002899900012623b9f85b1fa94a6e7b1b9e0014b320002446959f85b1fa98000def0080002278118cfc26f494a959cbe888107322017106f2f11b41b7aba2000379c02000088e07860bf3ed24),
  (0x30159d0d16c1494a7d951d58a89510b8562e9,0x105000001f9c040002164046111e0f742007e50184063c400004b2e7980012d0b9ec69e0012d0bc1003f180b9e600049f02994ea4000049200004ac2c6860012b0bdd0801f8404000093a04e1ee6a55cf3000252173d8d3c002521782007df0173cc0009360667462767063430009385901bba89cf300024a173d8d3c0024a173cc00092e05ed39a50898000512844820009185960a1484a53845cffc000a594dcfcc000a594dcfcc000a665373d8dcf000a65cf99c001210d34142909918d03000a26410004b8dbb3b1b994a6e7e600052ca6e7b1b9e0014ae7cce00095185bb2a593ea673d8d3c0024c58d0c0024c71a6ec7ed765cf634f000911634300091180000289343b306e74ba665bae66731d54d356b4a5332dd72df9),
  (0x6752752b332727302e233f63785a7e8b8,0x800009317464000931172d0e494a000091149cb33408594e000096653c0000a595bb0a3cf1a6994225c0e90e62f9f08caf98661a21491079561c19295ca22e4314a959445c86298cce490014ac006e53fbf90025a005ca40156e541bedc310042d002d002e4e00b8a10250c9538804f20090f614f42dabb6b1010000e7700eb001ce956be5fb6a05e2040001fa406d80509705aa00dd61a3d08c20),
  (0x1c4890c2664ca7b1454ab56b8aa57,0x270092e021ac0960940610ec628af153a44086cea929f00c0005528e0fff9f8d9f8060002b614de0a5834a9e0b8191a669c362b35946a8580a9691614851e66e6050a150e1509e8),
  (0x326902656ad721635e6b360c171d7,0x11180a09510142605a29a2559d49a2491b1b93f9650bfdd04b5a56612f8fe039a8cb1724444a7f4d435928cb00004f317c232fe5694000026958ca004bbde46f1941f9711ccde0e7f55dd24b771e5d9df94edae67d16d32b95a00),
  (0x8b1639b2a510ab58e70b7745cd957,0x537352a8497a3b4a8a4f31577ffc2c4a2e2a3505f340ac99f32461d354054d50226a822eacd9210e955474322506b1467a92472d02278940e54ae78600052d134089e2503995430be4a28c44855a021bb2cc08cc0500894050150140),
  (0x45310af5aa4fa663526dc68cd0a57,0x924a2316a9653c0000a5567f892650e58e2525147eae53651db79247c53191f96d3d987265f4159f57bcc8544667d5ef32284700009318333eaf79924000024456f5f3666a54b08e00012cabb2c5ad48f32ed529f7b9ae546d529f7b9ae6989fe89136627fa24),
  (0x2ee175a4278f17455d2215250c137,0x15842c27c30001190bde2600001170ac800004c8be180008a855d2a470a66ba2c586c48b161913228752c9b8a63aa9193e1f000144ab69d092a4d422233386a019244929afdecd39a8439cd449cd4),
  (0x29212b2e7d284d5464684f54817e595c8,0xa057c0746cc7066b09261b354d1992a5701670ed3eea0036b5d4006d71001b6c89d5f640b1018b35009b00000dbc0bcac324040003990246fcf7f96f20400039703d01c2844f05cb310400010d83c09909d35b08bdb884a975e1c74df54481d889163340b9945b10d14f449251900085419cb9af2f4b482b27ebf15200002951ab331752b47df7081a20434b1acc7be0b50a7f1f984291883c641ea42a2301de061),
  (0x52690ab6650c9459962a94ca502a7,0x52b0d57426611036884e4c6124855dd735b23dc03cbc70c730ed410f3b5099da8a83078debf4b000004d88000098843e31a89400002644412f2ac6450d589c8d30af83a0190a5ae795ea6307b1092615f01d1b2),
  (0x5c50a1e42ad715348aa75e0e93b07,0x8f652be05f4cd95042ca84ca65bd12c353f2486afcf635648b6d9934814c602826440508425a29a22251840025c6530efe0928cb00004f3204002546370d5a2b65000009a651840024c65da5637dd24b660c12f79a88d1fd5589648938467008d2),
  (0x6b795ae56ccfa156a4ac44caa7ab7,0x1210c77654a1b2a594f000029964bb2a1613a67d1f547fa93c66f86f13733d5650165496f1884c19b5cd05518e88e0124924bb669df1b2a559a77c6cc135428840042a08e4c9fa27dc6ca7249063c580cca8200014aad441661454cb9cc0c0252),
  (0x21302e1c429564888e64434345433b3b8,0xa446c18951376b4e48b49c66660c4cf34a996816c0381180c3532d0400010c82b0000040502000108409c99aa26421008000020f811a95964937229020012f0c820020e811d622a1ccfb21129020012d0c820020d8122bffa7704656e629000021104e1c78c21dcd27512f3467bd36cb774e21e68cf7a6d42c9dc61da0bc251d73841452f985c000150c45468311389191444447168eb7d4db8c4),
  (0x56c321292129212e181e26262915391e8,0x519300005128450f106cf5193000052800005280000532f80c000532000014634106cf60f8acd24faffa636d983e2af492a3fe98cb660f8a7a24fd3b76c71d4c3d6944d9c3be92444793494e00162db2e78823e42992b284c6b0007b12aca21cd4c34),
  (0x715c8602e138ac723a1d10508301990cc06a9,0x29c00009917c180009184000091840003c7028c68c0023615865ab7b2a400009e400004f2d7c22a676801210b62a646801210c54c6800f140ca6d8a99c68014aa8b06801190ca5fd204da69de0d263134a95c1a4c62699418202cc94ca70537d4a4a5c056e08edf29b5a80eb3aa688cf565dbcfc1242300007d41505e6a48a2a634007cc1545834008e5f1d9b2ac649378349e9a5221c64ee64ae7300007b410818919420000f582a000008f8556b1a26358003d20800012309b97cc24),
  (0x2727575c35303a212b31353735759bfc8,0x21c7f9fb24520872d5649f018000a670f097fd5da5f418000a263dab8cae1fdf36622912232e118eb7d88fdd724ca1cc20c4838464eb4b12127975eebb226c8749a1074946eef272e1ff2adc9beb520ae236e50c4e0d5611a0a6340079a05ea6340079a0525284f830001270b80000796058d180047c2b556468986be11533b4009285b1532340092862a63400792055160d0023a15db973c24),
  (0x81a224804a30353941527e7a2c303a238,0x4f931bb0008f1c636438008f867628fea7c700011a348c98de3000a26208008e865b4e3c9926a10c999f26376001122c6c87001190d86a4912a208008b86494d87e6664bb495120a75985c3c74bc2331a3000888487098d18004789ac47458c68c002344bb963d8c94c80004d2c6cc70011623b94232e5294c80004eb1b31c00448d2b28465ca531795c54a7491c946b3f51e4874e5019ed7c88c205acfd0),
  (0x2b50212b29894688522926262e89eb678,0x4478e6960b2f4000f4a026dbb1db329a5f40b124898ed3bab2699575eb0cc0001e74040001110b1a30008a2054549a222220008f1248a934a327c18df60013cc9a30008d125861e8129a6220008b1a494c7bc655da2c101d31245be7924f1a772e647b6dd436734cf8600022a1506358003c6809410809d5427c18dd80044c2c68c0022610000f1602c68c00223058d180045f029d544f8e0002221882002210531d54),
  (0x4ba31b3816121b1223121649715729298,0xb188880023b078305cd4480000508d1100047208000052880000504333d5ee9ee6d1100046a0c9852a7c3b397522d3e0da48aa52ce26e4ce31469eaedc49a300089415d5952000013a2449a300088c1b127f3252410003d680c5c952bdf655daf72d2d2aed7b8e4e9),
  (0xa3812e9eea7eeb212952292129528aa48,0x3e380008d8591180046c338a080099194b824bcb4cf9e00023219880022c815ea5c12270a6d5c97822e39f8e00022a18880022a819c504004eba5c11faaa67c18dd80044c2c68c0022610000fbe0200008a6058d180044980a6b3f4a53c0000a2508a2220008a205f0d67ea53c0000a500000a500000a65f018000a64000028c62200089e0690d67ed18c24e491a3d14f6333e0c8ec0022462370dc90d476a4fc666804d8248b1d73675998d6000f9a020800402c27800003e580800023f058d180047f02b588000093410000f920200008f419063460011f40ac),
  (0x1d08c745c299756cd5a9cf7194970ae13c639,0x3343984a4e9608d54f924008360034a9f24802000606401850053e8986402000360c026294eedde405f403f8032322e1aee6931020000ff602c6b0007fb010000f7d00cd2302d176a36e209f0c00045a0b40c6b0007f901b405a026805a781c98bd857edc884f831bb0008ac1634600115820001fdc0400011ac0b1a30008ab01634600119602b70a9773323eaa7ed889f0c00045208000229058d6000fea0200008d205c000011520200008c9014cc30ded27abbe1eba24f831bb00089c1634600113820001fcc04000119c0c64c6e30009a858d180045380b1a30008c701520a11694b8a849057f14a940000aa647c030001562c3e3800089418880023281a27141001330882e3f9aacb75b172da116708654a000056cf8e0002230589c504004c4317912517cbcbf54e8b318c33e3800088412271410013e31757687a4ceac2129f2b8c34e91931be3000ae640c8e67958024da3c372850c88d1783066e4cab4245ad0e1),
  (0x151b35746d92303a272c35373a2c2c308,0x426a8230c86854383943001122000024c5f1a00024a1747c3c781920000244500000918570807c68a52cca6f8f400052be340004842ed76ee4b79ccf5af96c523921d68dbb4e236232a2f79cb226ff7c18469219d6bf90745e519c623732074458e7188dcc82e118f2652df0c8a43a8a9a4a496b7e1556c72),
  (0x98b8fa14cadab52a7d0ab5c713ac7,0x293c9000924d5cd204c92eb78f8f66986ac01d12c04192485d9560eca13bd5432b4d29431c1f964e65d6659c5af8232775098eb89d12c3a6d24916ece15b64977f5ca42f4c2e5680446e1cac80872370e5640),
  (0x4981843e434c50111113696477be77298,0x28c60b09a0642e80b894d09945bdc01f45dc6b5abd26d5f07229a1328b7b803d8b847660acf4441612b1891d68536958ca2219ab9046e9fd14e24926bc42f9a6b64ba9129be3dea68af2b501ed8ccb027bc1783c28a00023a18c300011d0882965148100097193c90009711b0ae90000232193c900095142245e94f24a480008b8640800498be4900014af924000532f91464e519a480008a85f248000a24f2ae6908646ebaf57629),
  (0x986a2eec8cd0ab5250ca299c35ae7,0x1180008185ca33d071330abd34444200021c62aaf4d284580004f318000851838441892800004d30800083151f943d9945c09488294732835ad2492af8f6a364adb226aba98eaa09c3aa84202b87d14a320004b891275c3e94840009518cb00004f3190ccb3254a32000498800009a5c94d09f650eed2bf38a9),
  (0x43303537453eed1a55215973c4494f718,0x95cc2934f900da8a31c11a6419f911cb04699067e48d019b558c3c4524dbe85cb2190ae3178ec0546f4ac794688939b9c01e1819a24e6e70078605e8939b9c01e181619f0529dee1daa3140e30400010182e7e00040608c210709451000012e2e7980012e2251491cf0c000a2488400043431509635089800052c22e79e00052c22600014cc6000216183b158213460002121737e06692a58400041c2a3ec4c9334040020a173e1a001050a7e06492),
  (0x1926264d464e91514b9e47772e19252b8,0x25b4b6936c1427895655717d3322000255aefec79022999184002461304eea261928400242164dd0f4800004c8b228400264592840025c6447464953400013ca5249521056668000269976befaf54d253860024465306002446680002773a02cfb8d332508004b331f66c926461000925728c300124bc78f3e99265b76f082d32df1689ddc42b124d98ea3dab2),
  (0x1989e521e24288a44912090724f1815056299,0x156d7cf6e627cd5db1e75649d128849af3804acd28849ab3804acdc94424d79c02566a4a2126bce012b602c86fc70ad31430740b15000004820c83153a9000009b1000025e164508004d8800009b8543dcd4992200025a164aed6d13220002561914a6f9d9914a6cf99714a67b998000092856d79a59220002461648286212a26325152c19a59100012e344bb1d6cd98e2ec7ef76540bb1fbdd9),
  (0xef4a18192926292e4650aa6f5a4841768,0xa22726e7007af019400012b04aa6f43a4dde700a141920001210db92741339e600048a094065544e12aa420d16ac95a742d13595ef56cccc0d5fe76a65e86b8cfce99cf300024e17030aa261d2300024a11075855200001322e78c000991748c000918400004f8d8bd7ae78c0009e600002421479b6a2d9334b9e0c000ad7292a1a2ccf3c60004e992a18decce9180012637751d273cc000911549e6200488a88e9392),
  (0xe84c363d179f5d2a18f9dd94964d098486f9,0x5ec00c0249c052c01c084800000f9202304000100e0230a40e073cc0009741e81a4006f10161c4000049c2000048a0b9e60004b60800012d82c8c2001270b4800dde0272422500004942e9180012c83240002430441d6e154b29e000053329b9f980014cce00009185d3300025706680004820ca7800014e27d53436473c3000289748c0009541a2c61ed4a7800014b29b9f980014ae998001298329e0000518db6a471324e000095174cc00094419a00012b0bb426cd52ca0000931748c00093c1920001290db927a130dc4a108938d210b6cce99800124833400024619684c1a),
  (0x327502a507ac9d4ca4ca540a94287,0x4d857a245615e9511201254492a2bdac976af6fdb4cc2ccaa13e0d72d9f80089163651689d5945a4d70cdce24f925346e998d00684b4579592222bcac92597cb810b2a0be5c085993aa3f1200),
  (0x3eb4100b14203827702428492e1d25298,0xf43ba21c65270318c24003ebe12001f602001f5709000fb1e8c93cece11095c08c10c0613829965100001250f0cb2921112242ebe2500014af894000532f35db832642112b0498452d2736673d800115090895724b55c5d7e314c7ac29d287111ff25292ae916d9),
  (0x54a942b5262ea830956345aad7207,0xa6615da9b2691149e1d192b8792c2a9952e4e9a16548b93a6859962c349f06b96cfc0045c240cae093687a6b6ecc8a15450f1f9449261e3c7b60ca4a3bb5baa80a6c6708e8b3f3473d00c9da566160416579a88f3c12),
  (0x182c19355e52ab4674416e484c2e1d3e8,0x42806040001e181305f037c258000011e82f1000012482e78c0009a854064843a63000266161d2e154ae7860005280000532e98c00098840000284692e1674c60004f8e487dbae78c0009d15cde32002744dc99d49a4f00009786427bd4e7860005128e98c000991909e75d40c000a53cb9280932e6e1900134901a0524cb53d239a14dc3968522000004e89873ba),
  (0xc89d82e16649a39f0d7ad40c17277,0x2939461e20014b09e12b5b554a7044239b24e7b69d381695236d3a702d31827508a1508a261e6ff1a4e78c00099171807c212800004f22292c4fb31eae127b5aa6b59b39e01f318621e494167e788bfa54acfcf117f4cc3ad20480),
  (0x69df140810ce423ea5ae05f4d8357,0x2c1c289b19c3920000134bd0007741121bdf5bbfd114e00076c16b7cce4483d338632de7f3d56668a18929a96907185f61453561daead0e2fd946d026a828080042c23e190d0972190d1084c67e82492861c36186d952b9e18001462c5542bfbe74c8784adaaed2e786000529b0a41f36cf30d6f471e6de4248291c56a511),
  (0x7d5721495e6224483f55874a28434b308,0x15271000144cd6ce001cf8191faa8e19e5b380073a0460a00d7a53086b4e92a200009d6c87bb338cc00004b2f4001cb8151ab8690000124bd00072a04413de0918a53126cce7c19b0010a2f9d5451100083173dfa7491cf833600204543645494a708b9eb67ec0052c440021951a2e4b999c8003890261aa1c2ca643935ad6672d9c0038502cd504f4001c181638769c90914b368c7948),
  (0xa533d12914ab6c806f23990aa7c3a248a6269,0x1366e5b3e0020616c9dc001030b62e5b3e0020616c1dc001030ad83001030800040c218d01cd2b7583173d6cd8008085cfc00080868d72dff001010c0bc01d9ab8780319d0c00087182d9c003bb02eb31b5d882e44e8ad9b0010a318001dc8193a3928ca256112474300020c60b67000edc0a7ba0a537984cc5480000a59530000295d15b3600204630003b50335018adeab0924c653d7d1b1f2498a8a72000ec40bc39f09a6b9dc2a238881b823f58d63cc491800075a05205b060021b05ee096c6001d581000081c1185200003a90200010282b60c0042e08c42115b380074e06220010182f74aa4c000009f18ad9c003a5031100080417153f549c4000508c949680762691faabb59),
  (0x1d0c06a2c1a8cc5c75503a1af05b074d9c9a9,0x21c9ecf1e2db98c326dc2bddb9091d55179eb84610ea4d03e9259b71d2a75ae542b71d2a75ae6260174046808000711015b180071101a47224b204e7e00040608c0b63000e1e02e80c33900a39b904e7ad9b0010082b60c0040208000e1a02b60c0041b02b2d65181bc30884e7e00043c200010f0ad8c003858088000041902231aa8c29b41889cf5b360021a15b060021a10001c240400009715b060020b81160d6c87986b0a2528c26b678c00513092800051329c22b678c005128b60c0042c200010b090e4001c1c05e20cc236a599cfe714a309b9eb67ec0052c24e7ae00052ca708b9eb67ec0052b9e180014ae7ad9b001090b9f8001090b9e180014cbd00070501716db6653ee2614aa919cf5b360020e173f00020e17a000e06032301d4705e01ca2048ba18001050ae03001050a74f772f2dce890a5b1),
  (0x2e5e3533272c4a3533191b272d31c83c8,0x2e5dab0f897990d57005984012e9bd10da928ebc912ec4ae54cbc912ec4ae66a8df77244f0f8b8aab2502000865e51d8afda52add6d26bca3992bae01f6e2f33ba4a08c74fa13a4310c922e1411b5e6c910f5637ecbd2a02000533308001363492200053338140009b186041ab96d398e2b39d5afa5f11),
  (0xc4857ae5c6d1b6c31e971e96ac557,0xa4000052ca9800014b394bb7690e58d2525247eae526576dbc923de996b6e15612a61d014046c6692408a016a5b5ef482810004060a23f49ba4c16221380b4e2b2b72baaa22e1e361d964841955764488000013a21f176c0057796b21b140800216192fbce20544e19c728e8cf4a1e2806b5ddb361333e29fda0054602688a3dc08433ab36b42858910c901ba2),
  (0x4157b24429b6ae329a4292a64c1d7,0x840721d4a327c3c0004f8e4ec531d4000027469193e1f000144cb69d09324d42223358687692a494d4d9660001d0810006398045da414a6d2b192e8452fcd28bfd244864f59280018d6011253375d95768c3cb54d1c9422472514ab929248a39a),
  (0x2c6359969124730964491e1e19231b1a8,0x168640d8eca1000023617c300011b82daeca200004642c0000235063b29000022e18c9f0f0001322f860002330643abd4b6006002a940001c140400192e01162c5725468156a66327c3c0004e800009d1a8d02aa6cd325b00600284480006478045daa45d006002999693b9bae58c84e9dd981308855a3da4e2f1348f2f4291e5e8),
  (0x3b4fbe4847444c3f434b55580f753c3f8,0x9611ab83e8a518921135264220c45ffba8a337c1aebe000a58cdf06baf8002998c73b2bee285fc0a7197d21e9bdf70585ae25200ede47de056cb233a3bbe4bd0cc881c5171126c6d0f922ce1233030a10592b38c4212c9ed2402a829c446c87db9428a99f8ac4985d9e64766175865cad12231f8a583bb1764dff1f8cb0096c6001c881440000b648024c01c04b73000e3c08e604b73000e340ceca0),
  (0x2f3b39202a30343a1a2e9c7aeda53f3f8,0x13ac98ca309caa55a335d88ab88d0ec8efd100c4c65b2222423a550adec89741ac2e25a48eeee2adcf0f264ad37929e6d046a9d5a0b4176107e2427c1aef00046c2f835cb67e0023618ba1cfdab22600001190ad818008c8541c5486ba4a70000264633c0001322f835de0008b85f06b96cfc0045c2b2660975a797c1ae5b3f001150ad818008a86460a72952be4444626081c7fb205618acc1038ff640a631),
  (0x7fcf693f262b53373e1922402a2f2e308,0x141eb66c0040c280000488ae11903974a30001010ca708b9eb67ec0052c22e7ad9ec004b2aecd714bedcd08b9eb67b00124badbae1f6fc9c21d65965745f18d4ed912991106f43402928c000432c6c483c6ff7942b21403dbd0114b0d986ffc99c4c679dd411850dd684000088848b6e52458387febcc91fc47c684f4a8d88f8d09e992b8ac5050a4),
  (0x8467323221243d3f2419254a252d507d8,0x51800084c1000013a24000009985c552d4000014c800012b0a405a01e49948447ea161664e111fa84299843622c907ffcd32cc00004842c3760d2000025c43d2f10917fcb3a4ccf75cd2430d88825400800a5748287d94cc61a3da0c93cf058aaf5341eb66c0041c342e74514600020a1845cf5b3d80093163dfa34),
  (0x831009c4b260ec8a432b8fc8048230acc04b9,0xa4000052ca9800014b08b9fe0004842000026c5cf8e800424335018c85d8290cc653d7d5004c895a8a4a273e1354106cd3e713f03c1a87e1e07cf52329037052a1a6eab45233cfae91d3c9a3125c9a95ac0da1d7945489a95ac0da1d794680800408d2ce05f08484447f3eb8454e45cc49d11367ddf8f30a24a79a90235a1e28071b6073f00020c815f820000864158400010b821039f80010540ac5180008541e1416ea14),
  (0x8519231e1e67a819237c1e4872438daa8,0x2965000107080000532b600c005334902b36feba54b63329330355bd2a46c79324a000214489080041e0ae402a9650001062000014cad8030014cc840020d06920166dfd34a96c6642673d6cd80081c15b06002070461aad6952363898605b060020306eea09cfc000804173d6cd80080419dd42708080043c289dd4508b9fe0004943c39f1d00086864f11600924000024619c22e7fc0009d18080042c2b8be3b7b52),
  (0x6027172a7c91ddd64043874882011a40bc449,0x1000042e0b9f80010640b9eb66c0041902e7e000418808de1000042a0800041702b60c0041702000105e02b100004260b9f80010540b9eb66c0041502e7e00041680aca33a0000a11422100010882a1205040400209815ad184e5e00014cc24a00014c8000052ca00020f061250000a186125b146002861849400028e18494000283064200104408e672d19d00005128a0104040020781552a8c272f0000a584940002961250000a1861250000a786420010340ba649b24a00020906726154a000014e2000014b0c040020481552c3646e0335480000a59cb633e13511de22547ee6a7668494000289849400028219080043e0ae422a100010b0c040021d05549cd925000109090b902a),
  (0x7aa5514d1424443229264e202a291b548,0x245b00600289902001223397655913294f0000296535b30600296608004b32b76542fe54d304002495dd56430714a408004accbe318898732965150b9bb169000009b1c911d3825323192a4248c8bb5b303ba638ee621b2a400009d3ca20ad0dfa6f0362092478ee673b2a363b99cecd343340b206c066017571251d520),
  (0x34114862f1d908a643218fc8f7e0c8544a679,0x7405000295ca909af5ddaadaa8cf5357aaf52fbaba88b72b6167863a4438df325272bbc897d56e96adfa88910e045ee92befa3153323861cc1752e596a510f35344a54f0978e21e6a6894a8d1b81c628975782bcd57512e567996ed8bc137718bf00543a0060fc0150e80173f00543a005afc0150e80163f00543a0056fc0150e80153f00543a0076cb669d84f714421dd54127550a85ab073440000498ad80c00498ac043424),
  (0x58610305c653233e85fedd6a5faf7,0x2744abb91d6634cad21e925c4a3ca19b054ca653593dadb79a715da47b0d9da254b0d9da26381baa84a0b8eaa20000246120ee83a53800024219808009e655f17f84a9c00012e330100134d9543cb0cbbfe2bc17a6000024c5df97392490386888d32),
  (0x267952eab45e903f3e73627f5d194f518,0xa205c05bc2000045e0ad818008bc1000045502f1670704420011682b954a400002698cb00004e8c64b6618009d18cb00004ca0c8200115823b155353a000026c56c03001362000026306210008a419ca985b10b60180099188400227066519600009e6325b30c004f32080044a0cbc5530200134ae54d4d9810009d96d3d1262232c0001390c820011f0aef163a400002798840023a1911e872534d19600009a86410008d8647ee74c66725b30c004eae5b76ef4653112514a329b30c004f2b917eb546536618009a65ca2089),
  (0x26293e1527213d9d2f533035302e2b3a8,0x2b90a37d3237fc56f6d4ca2c0010d40d925103b508720411891481046249281061c24b9e59740500028c40000295d014000a7163aa11a651a643becdacca97405000295584e8672bb996a66f3851f214eac53862588cc7becd8f4291bb2efc3fdf31df66b83b498e7169beb6a011),
  (0x1a92440e1a8c1e5829542e2e1d232a518,0x23201e08000205c056c0c0044a0941f0000327a008c2081710c004460a2e246c8435eaa74c000056c00004ac28b8860023a1b53576db52489916c00c005524415b519891c92a24e2cce8050002a95c92a24c2cad5dab5f8ad2d776ad62614c96303e87ad025c4c8bb118b6254ab600c0052d2c462d89),
  (0xe5c9d2c60e8aa08b518316a7543a7,0x5320036c33010013c8edaa3ab82a53200364330100134d72d8a948f5cb05c2d409fbc82317bffd299490b6c295c97e437192f75e4ad88c3aa826082d74281001ac47202af89138800da700c53f8e968c92fe7e9c7f6a50e5e66b03bb93719a3ffbee88c972340224cac612027e00db1b0aca40),
  (0x313063643c431b5b4d8f52764c36222d8,0x27c86c8d93e914e8ac26f93c93e03000144a1aee002ab8888be8300014afaf0fc1db70f60c62f777fc6706398946ae0b65ebb90528c102e60800021e15b060021e190ea150e200372402b766268800009315b0180093171001b8e01779d6e492d80300144a0b727865950800d282ba00c00528f4b1c257f5300001248ce7d2fbeda52b42cfa5f7db4ce2e39c91101e5a8d264),
  (0x1a262635351a2a7abb5a3a5e3a4835338,0x13b32344b9809c0494c7710fd94b98ccf581bbe6599043f3afa2338a0284a060f3f09150000048c2e20037ac02f2e7446cb24000026c5f03000136200004842e20037a40273ddee0dd2f8060002b64160baa0d97e6267049045fb0119900009a6a49c1241135f0463c1b2c10bb5e3180000964ba50e5dda49470b0829e67950b0b0829e679),
  (0x6cc8456a2129431e21246b46492f29d58,0x2a224006f605710c004560a83ee2000024c5f0600024c624006f205710c00452080001230daa5292000122293b155353400025994f00002965ada7884d61b3d648f64a6eebb32e218008f848b30a23de2d74ac47a2c9492a44eeccf8300012a342e218008b86c5a89f2600024c4f78a8d27c98000911b11e7e25252c95226a66ddb00301d3494da0009594ca000957ca6d0004ab6536800255d6e5f2c089311),
  (0x1e214e1b1a2b2c313486373a563546778,0x10deceda421af444b5d1e000fb370e2c75199a5fe8114bfd0502f8258590a297c12c2c89cdfab901cd248b3ff495f6f95080002969260000a5887d2bcbbb25de630a841f9b92208a6655e5b084d811909c0159d801051791b202439ed73ff7c812203b62d9cf3c93104b6060022d05a014aad2039dee9710),
  (0xd4a502a5c50c1e4ba933464b8a187,0x20000134be0600026952536e959579781a9d4d5e7979250b0ced6264317694b4654c2b28491594527b3de92086bd392a4000052ca9800014b3557c9726588961d32928adb83411697f81a45bd12e632dab125269851508e28a8),
  (0x3027c5a7531a62325b180d0b2301a1e056979,0x4d74b8003c702399f576c129467270000543033a465e0000a8604b0c197533b98e0c81c1d284d7180022505ae300046e0b4d44ba25000004460800023504544ba4000026616b8c0011082d71800233043effb49466a0000ada748c9aef3000548ce9193e0d77f8002a46748c9aef3000578d1c3cc2ec668cd400015a34953ac43df4cec2a96cc37cd768b2bcd1988d19a80002b97ca9d29cffa6761547e12be49c6d218275c46938e40009d9c520004eb65111d2fa621f3ff979251935d98002798c9f06bbf0004f337848eb132),
  (0x3a814d63171e231a2c34533a3035452c8,0x886bb0003e70232000013cb5c30004a8b5c30004ac22e1535d3e000f8c0c6519ada4e20004ecc20004ed7eb08932f6852748b9da95b942b130ada34510f443e3b259199f576c26952000028986305259cc797cb2b5ffaa3f0461c04fecd8bc9ce43ec64f3a2335d8001e58115b1e8a21e887c264),
  (0x272b3535266f367cdbcbf86cd8654c908,0x29065a7f325384e1fc3529331941f975dccb3082076d9046fc06b014080003fd02d760007fa04c118b2416402acd53c348420d760007f20420781c306b58dbde44d70c0012e20001fb816b860009785ae180024d05a640b8ca0c74448000095146bb0003f50200004b420000496086c70df0bee80c5ae180024c400002940003f302d70c0012b0b5c3000492089c9a122455b1ea324a00009117b85527c00478bd4529b5d8c0014b29be0d76f00052cdae9800259a442a93e0023c5ea34a0000925c9a5e543af86b2e2838851a2ffa5da7a9919ae180024216b860009785a622777935a888),
  (0x70b975958af0657eb8d1f4f366ae7,0x24c85a19b3928a6d34d3a045b9b4c25c7e9de660801e30748bad715836231e39dd960c94e6bf2ad74a6b80c0015b9158ccd32193e68446000154b5d98f95443702311197fd1708354c663334cd99798f1b1427db5034444c739824a700002797ebf4d23994e00004d34bfbea54aa691b6a0c1f69),
  (0x8a78f1b2678d9340bb42a649e3457,0x51200004b8cd353574db50e499b2306ea92306ed2a54952307ea92307ec33a88ba1b5249155b8e22eca536b96cc7800a553bb19dde7a6b3e5217852778c13dcf18e6591c744245400007b41038e8849000009b11524bdfb2),
  (0x35334c336a752649312a4f262e1262838,0x248b70937815e540b70937815e6705b0c003e502e29aa2000024a109aa4c00001230ad86001f0811029352a500002b64982001210bad39d709ac148cbc6600000a2502099e57334a286f59f4e99229e526c4a1130000a5838ce129eccaa83a8d64d5643ffcff4ca031422c00027468908001230ba6508b00009b100001363921000242197aa),
  (0x94a050c8d4b3cd9f104c51924df4a1ec86729,0xdc00e7e00a0a6002d7e00a0a6002c7e00a0a6002b7e00a0a6002a7e00a0a60039b939ec2904b61800787010e00000d990084837490279001b2e015bcc003c2808e48e46d95209e4006ca8056f3000f060378112391b65484d70c0012d0e80000781014c060e022a49979135cb60f0012b0ad80c004ac2b618007fe056c0600248815984f7de57051126b8600094840000948500003fd02000048f0218d06ba77123316b96c1e0024e15b01800938400002956c3000fec0ad80c0048d0223bfe6a378d9628d08980005128436430004942d92095107d30114a708ad9e30014b29ad9830014b29ad9830014cca6d72d98f0014cb66b60f001230d2a412a20fa6023235c0c00144b643000484318f1b5e16b95314a6b660c0052ca6d72d98f0014ad9ad83c004b8c26156d3c7d060551a1130000a1121b21800254631c952ea1d546291b35b0780093184c2ac060215234a31e65a9d9d01d159c766b60f0012cb79436306eb164d71),
  (0x505c63a53433305f314e3634322b34358,0x10000098851718cbc36a539500009f15abb3dc7030f324e54000274489be1301f4d4a53c0000a59900009b194f000029994c6505cde77337d708c8a1ae546d708c8a1ae67ae0a6d13bca64000275b232a04dd6a9918cc43825928992400001322f9cd06aed2a558cd0d9985e63dbbe39e84dca9377c73d09b9b88748ddb493fddee3d2a9e4ae4dff006c111),
  (0x35292b29274d3a2e262a3214182151908,0x289a0e4a8f8fb2eed6a2fd699131e3b146548c78ec51988581aea494d00004f2f97e6735b29a692bfbe3f27a565fd0ed0bb9a7cfdb3d92b841c0abd2658c9f70d7fe613542869aa2707c35692000009a8489286ccb12a594f000029400004cc2000014cd14366589),
  (0x9d358524911aa94ca532b5c524687,0x135c18002645ad9319124d7060009e4db7eb28caa3a9e46d6ca7661800275d2a69e670e9a872d2434b000004d8a848e692a26698d0e3ccc9b2739b99a617df3c1b214bd8a4c34d0364b08492adb7e9ccc9dafe75968a9841a8a89020023618cd5774b000004d8c81001190c88d9992),
  (0x964f412b75769e73731e47482d202a288,0xa6400026451ae06000a25b30c001348362b0ea790000259062ae4fd24c00002650602199ea630682199ed19600009b161ae0c001390c82845248cf00004c8b66180026e18c88e7aa58c9800029633c00013cb66180026a19726fb268cf00004d2d986000998644a92494658000275739608009d72aef295988ad58d29c00009e61c33a109538000134b956c1c0c8ebfd31984a6b1cec092558f1987b2a4c78cc3d9),
  (0x42248d48d1d924c6472192c341c1ca7585159,0x800004c8c22c000264640504e24eb4862a111800056cd00004f29498728eb6b8405146880002698579bad900faffc5719c00009d9c23c0002763cda6fef016b1338d37747e054de0c4b26a897d7d5be1f95140000144a6e754aedc25f2a714f63e973d504e4872356d5ed601ec05db8993d8508803afd5e3c8c3404c14204061060000022f8118b86b830004de0bc000008ba060c7f005d1200465193000051293200013a24366180026d06608008b605b6dd51930000528000052cc80004d880000532d703000532d9860009ac19820022c81a5b75),
  (0x669999330954d29f4bd3078e8d2c7,0x172c2efd2201cc71e038064b36177e8f13e619d446bcda51201ae44a0633f6c5b32d830010383c01c74424520400254475bd0fbd6490000093180e69b70f14a961130000a50000244681cd36e1e2986e99c9ab6f2a8a488d0e6da5114df03ee9f52e8c607c3689884b472024),
  (0x21526c2e2b33126c8a4f242623192a448,0x2164aee49648100093174af42959940000144c81000911975f4ee4d48c5deaeb29f33c4adbb6f491317794d3bfcd6031422c00027468908001290ba52a9422c00026c400004d8e4840009386460bd5120000494334db51ec932547bfd9972239404a92239404d3819d2c6988ef7928000028930f883b99),
  (0x202e682a3263939e7d542623476458278,0x2b111489245d86b142b294e115b3c6002958eed2b3d569ae120040948fe3280e38b39a11c00024a150181c56976891423800048c2000048c3400001208256976892844c000299c5b060021381000025e115bc55cb2850c000289a808004b42ed3b6b028f4c28600014b6b3d668fcbccd6f64542546f645426000024a105ac546324d74983c0048c2e97a33bb6a94c10009085b717000f605cc17c0876c8),
  (0x2a4e262e123f9c701e361e1e131e29138,0x247079f9792d70300052b4c274c29661557981b280a59b5de1a6701888940001250f0d99000009e65000048c200002745ae0c0013a32f553480001210d110008070183a9abaeda8ce4d2800025465529364610d4b944c134a752408c1ba668525242cd4a28),
  (0x984369caeb2aa1fc793b3556afb5395cee369,0x508ad98c0048c2b603001230800041a80b5cb60f00122c0ad80c0048b02b60300121e02b348a508e000121080001210ad8300106602d70c0012240800012240a0000121a0220d8ea115b318009715b018009710000831016b96c1e00243815b0180090e0400002956c0600242c045267949a1130000a25212c000254486c8600090a05b1f127c4a538456cf1800a594d6cc1800a584d6cc60024c6535b3060029994dae5b31e002996cd6c1e0024181a57c49f134258000488a35c0c00144b643000481032be28466509ad98c004b329ad9830014b29b5cb663c0052b66b60f0012f830975f72a2d4cb6030012e8200004ba0a057b76aacad80c004b60800012d8340af6ed5598000208c05ae5b0780096415b018009641705b0180097a06260d44b60c0041080b5c30004ae0800012b8200004942355dd260000207c05ae5b0780095415b018009541000024615b01800972043d270494a940000ad91b31800253066080048431b04ac00d99b3180025106d10706de530000051311000819014aa1ed0f53a69553417704039),
  (0x35373c432730403f79535348505bafb78,0x1423a53fd551c8a548b5206a008907bb6b59543f4c4351f86858b3ec194626e13d99043a491dbbbc8479526725a3cacc453d3a9360c79b544b1e4006912005cab48d51fc7d8bb7151307478f64c2ce17d991a52eb6042a66b1f4c33631af15d046674a02a44c8eb6042a6750448df633b00f200347f0028e00b9820000839015b060020e405e40068fa004000208a0198508e0001250a82d8300106e02d70c00123409a01100c18),
  (0x409301832b5224486912156b8ac57,0x296d3992649a843c668c280011e30100081418f6a23c7b52914975264e5a01309926a10e1971fa7fad991fa72f198719d4291d89a48847626924ab55de64325ebf6d2d84a63d54131f8028da800b7550),
  (0x2a5c44e5725220fe961115c482112068301e9,0x4c6d2e8c9336433b007d1931fc017d08018b1fc017d0801731fc017d08016b1fc017d080163d802fa1002c7e00a3e2002ced920737b71b1c45900a038e0800021705a0000080604e146140008ac130d08cc5120004520c238000484308e00012b0c2e4918500022704000097100002521978aa5890002250611c000254611c00024e194cdf6c5c8a85a94e11f0000a26a5b69d91324a7303b3386ba19212536cbd9988fea2447f529d8a53a),
  (0x3a15222c6e60835a303a273433343a378,0xd9663d766f8108c11542f0151868b86cb61ca24800004e8b5c18002746618fffaca46c18002161c6bb6dc2408a66b80c0015ad8300042428f02c03984bcd41cc8010709c0b00e5cff33c0b00e30ff321d5dffb817498d1cedf916491ef82f350cd246bb34547227323d667b861de47b4eb92210e288cab925a6fc2222),
  (0x4d2dd1d3e9e6cd769d5ae968962b7,0x430d213e651200045339e0b17cca516345ea121ab118c0b3a843b572e88818e27a494c10004f2ed57a0dc32a60800269d7ee164e94cea465e93637cb98c114358c90cfebe9dd4a6693e4322a998fc01486c005b5d3a108b01424498e1fc46b2539aa50a452),
  (0x917f33244d51541d1e1e63423d4c44408,0xa4400089c18cb00004f8c65800026a18ea5551200044a0800009d100001330ad4bdd93086db63991364a4cf5b335c06000adb2515ad99d7180023a1199282874cec180020c8143926a224cd97569d2456ad3ab6c3d9268900022618840022f06eacba52200044427ad597522000478d2b565da86b8c0011a2901755098fc0148dc005baa8a240008911cdd074),
  (0x7f6360414330403f6c6d444c9030984e8,0x96c0c00458b0000cbfc008aab88285212e218008911d80f73e20f82225c430011cdd90857351553129d364215cd4554c52d82830303baf15461d0b91c82e421c90b42d127b06229e84ca4aa4634a24d7030005128cf4265255231a516d01800295b59e8b2fd9c43c21c627ac68de48c150b88619b4415dea0f932a466b980021681b400001d21004001973801182081a024069c2000047c200008ac16b8c0011582000088e04e2890002290441c256954),
  (0x75358b07f352e7a5d95b344b15ae7,0x114dd0be5e0a488c000cc74008a76ea53225b5b79661b492d59d6b441e47ee7b4caa52958c6705c060020f074695a150dd1a568800009316b86000931d8d3444924840009119ec361f5594a7800014b3100025993dda57a52d36e1386b21489b1941f8371cda23338910f4120b50c96e7335cc74a633434ea2f9),
  (0x5cad72156a6bab5c5544fa5f1ad67,0xa983b7ace7cc2fe58a36523051a3bb9ce637e5ce4936d5d86c4ca955761b133498fe00b0ae0026fcb549274af75ed190edd7da2425358750b891dc5848a410004a8c2bcbbc2ec96482000931bcdda1b4a95b0030015b00033250023199d425f5c8b320134ded84600066420046ee888944f2),
  (0x502a1d5a2124144a837f24242b2925268,0x16c06002544864159a43316f277dff4c961e36a11a38d800295b11f82fb599c116ac93850a54acd5d5452000010ac0f848baa950000026e100008520400004f4260666a400001350e498fe00b0e20026932004c7fcaf82c87fc7a9ccd36ff8f4e997787754154d85e921e4a104abd459),
  (0x3f533a6e4c355d4566a22543252419298,0x3d787e4a494c2e630000124caeeede1ca5889bc3f2524a61231800020aa0100066f2004446af92289000239b0055577a9246d6c2f5712e51a4cc8011bae46d3b8b2a11850170180080b01d8400008860741e4006b92005771000022081000025615b018009585e4006b8e006e440836dd2a998000029c56a01ecdf67ef127c83f53b6690f2f522f59fbc89),
  (0xc8a8a22614c4108474795994301a960a45a9,0x22d67e92473cbccc952c64c00014b4cf2f3326d9077493277fc4be9d4cdf802984800c9f802984800c5f802984800b1f802984800adf802984800ae1e121243035c600088c15c060020b407f0343a8521120004420b743a8800009385ae180024e18900023e1d8fca64935c0c001462c5c36721996b80c0015b2d801800ae7000020ce01000671600457218baed32b5dc96fa0f2a87315ca3cb11da03000528f5aee4b7cab980000931c6ce1386c234a44600000a265852299e379),
  (0x14935f26ea7110ca96158948829151444c739,0x502f016f2668c980002894705549251452d8d9bffc0215405145366fe700855019c0002290660400279d0a1890d9a7000089c19810009a75dbfa84ca9379c01a39801a222a6cdfe70089414454ba366fff0085101a222a6cdfe7008a30174c8fa9d824517319c0000213c0485d54800004d42000109a0340c0ccd4e980000ad9ae030005738000027a14a4c80134fbff68e2662013a6233000005121ff1eef3227693d23a99239e5e424a963260000a5a679790936c83ba01979001afd801000013a2c72aee3119),
  (0x4a6d81fd755475496e6f4c47244323268,0xb6018009ac115a0a726000044b02902d8060026906bb29270e138000449033020013383e0beecaa500000a5100000a2856c01800a2867000088e066040026504000029a1a3bb2c60b600c0050c33020013183e1796a4ca008005042bf7257a262d801800aa68020014e3e58362633401000a51d2c06da99a40000518d0040028c7caf7c0666216c01800a119810009c87423ad49401000a657ae49844d00400289d2bded399d2b917a99900019e28011060f43f289c326607b80212),
  (0x56485a8b910091484b100ace256171503e1e9,0x2000046d02d70600098c1180b01e4006cb2006b01772000046b02d70600098410000130820000264815b00c004c902f20036570020000274815d3a600002b65b00c004c702d7018002a448000080a804c1c1839ab3140b5cb601e002b95b0030015ccb6006002aa1a15264d8d75e889b15cc1dd99d3000015b22d8300100d00ad801800ab1715207db6018009f411aec32131ad34b9349c450b8766300008f6062d7580023d815a47fb3a832d801800aa5a68f4ece609ad5df1322d830010fe03932a3d1a55e68524d68a989),
  (0x36100d03c229148f631c994aa8a4ab3981339,0x4b60c472831592e22eef6f4767248e12091bcde791152b9e180014b409048de6f3c88c18d00b4799f23150938a11929d2f85466bd8f562aec8ecce259fb0b2540df0bf6464b87005d8ae1c0175eb87005d72e1c0175ab87005d62e1c017570600ba95c3802ea170e00bb46c8f9af64c4444cc00112fed002000b2620020340028fe9b640118e004ca0011a3fa6d9008000d314008001b3180110c00647f4db202000366100284e00a6f60032b0019833f894812d8300101f008f800001a60801000b252003c20062edcee679058804c040800d2fc00ae0300101d00ef00dcbe895122c888400008de04000112202d718002244060400697a00570180080d80400011da03ab61214d37c188),
  (0x1aa19d6e26f0fee9ee4614134351a92c58579,0x119e8d883c9b909d07ad8311caec5649a0b8c3b60c1ac222741eb60c472bb1592582d83dcf0004960a540180279c17916c01c61462509ad8311cb8c564920c2780004920a6601802691e59d55860f79314509ad8311cb8c5648e0c27800048e0a6601802773f421bef68c9d238c340f9364efb6944a0f945ae5b062395fe2b28983e326b96c188e57f8aca2516a44d2311cbfac69152269780348bc37d43d6bd2502ce2a83e516b96c9a12311cbfff594aa83e326b96c9a12311cbfff594aa9a1300e014aa7c2684cc38052ae6950c472fab1b99a54e006e6946fa87ad7a4a059c65cd2a188e5f563530ad7d7f4dda416c6489664e477803599082a2c64a862397562f4285ab802f42956005e85415008002ec263054040017213397d0242d5c016e10efb9c9050338f218c842095e005984431bb03948),
  (0x762e7a81948fa0db265075293d5028568,0x9a4006d416c001b214a0b66dd370a46009dbff8798496c188e5c62b24581a55cd30f80a65b12a188e5f5635e0a546006bc1054a12d488a462397f58d682a4452f006b41682a512e2950c472fab1ab062953801ab06573bdd245a91148c472feb1a905488a5e00d48221a9d24a9000014b2a6000052ae2950c472fab1a7062953801a7067287c6a4d31026b26536000dca385b6fe55ed3d0006a5ae0300056b4e05c0ed2fb916cdcf8cf4c95e005e417354024b062397562ee0b9aa0233b1cfc9027adbc017305d70d0fb520),
  (0x309f0a29a773a1ad4b9551298d4c48ac52269,0xa4140b8f6d6f1b0e61199430c950c472eac5de0462394562ef0270055022025780176814bc0200036608001a7814a8c00d3c0a5780175817808000d882b60c472e2b1a6815b12a188e5f5634d02960c472eac5d204cf0200035e0ad8311cb8ac696056c4a862397d58d2c0a58311cbab173817825b12a188e5f5634902951801a481188e5158b940d80005ca0547096c188e5062b250817c16c188e5662b25081741ee0004a102d83dcf0004a102950180232100004642312d8311cb8ac68a04000d140a20f7354c5a462395ffac93e05107b9aa62d2ff8049f02933ea4b6254311cbeac686052a300343028883dcd4b16a188e57feb24e81441ee6a58b53fe01274084041d5b062397158d0408001a08100000a5441ee6a98b48c472bff5926c0a20f7354c5a5ff009360427fb884c8e6c1eb60c4728fc56508b9af82d8311ca3f1594224363c18249466955030052c66e6c1eb6254311cb7fd594cc66e6be0b6254311cb7fd594cc66955030053319b5c95533005334cf06092696a81cd6194bf61e414a694f17b2b2),
  (0x262f2e272b9326272b3535141a2627308,0x10f2928b3250b551a3dd52a36aa347baa62f292863243551a3d8528d14c4275c0214614c00085174ab5d08727731d8351b2445f0c6f96486aaee99da54a55aeb2c0ef9976365c722988df3504c791a12f8623a244608db14649933fb172b52),
  (0x4e5b5b373f222c2c303a16497c80d5688,0x20000458b643c20f1da4a326000448a2c9b7f241be51c8000052b96edd94795446544ac8e718d110e3c25f3f6de5431963eee2425d999317b2250ea4e36e92986af1f52fc876b3376dba6a118601825310917008041104a1454c4265c021e18400043c2a06b00d16298848b80434200010d0d123799e6493e52000269929884cb8042c3280008585f290001362f97639f0b2f9480009d000013a2eca782c69),
  (0x32816398736424a534ca5629543b7,0x94182d46b0f3c4ce8884750ccc00004a43c04c529880009d120c159d53100013628f958775266200026464b019d16643c96f4669bdc3800269397b493129bdc380027685ed24c4c5aced242ff25a254ad7148edd598bc26521954bc2084d4d14000468aac228),
  (0x5a584956595d0e121218415a5677af7e8,0x29a6aeea096a614f3c32cf1557b68f3dc2a5d3c9348218c05118cd0d7a8b6c44b2fd3ce992b2ee9778f891830f2aecd4a922e850842989db18a074b38a43606210d6011fc04b9810600c15c10100080205970800011a82904040021f06e200002470780000874179c800009141c000013a200010d826dd5408000a269388000a26480008bc18a00022f065401368f70700052d26f747000529d53a0ac9),
  (0x98b8ca64cb8cc3de9971ebeaa8a67,0x3e018000ad847e9de36566db6eb76e9a7181a4430d9ec25187bb9d6ca6550b082ad34d0af490000091110d55725404000a5a2001ba17684a134dca61860d9bb24caa14930fa6e1e18a8800009517c180009511b2b6923d403788952be0300014b4500de22656e4f2d32),
  (0x3096d44502c4f81c120602c7e264222856299,0x20001d44507a9ca11e6248c8921138e73788ef500b205d8a53c0000a594f000029995836174e8e9ad7ccfbd1a2f85e93be63cc1de7a2447248bea880d0fe324bf1a4a800759ca800758ca8007584a800757ca8007574a8007591000eab95000eb05c3a9fc97423cb8a38086f027825843025580163a0138b8707ca352000013a2000026a17c0c0004d4322a6ebe018000adb0000096840018a4045a01d099ea3f4ef8b2adb6ecefe9),
  (0x5c6532978932ca5c855ae36ad85a7,0x11d7eaa517b4cb7e6d24c828f7127d955c894ccf400365029a0544435ee9ba400002796b830004f2e1b0f24a7a001af8151fa84f994ab6dcbb08a6780880491de1a44e6c9f6ed2a3d0e985a9e811fd2229ac827d2967a34e420001dc462cefa079ccc188),
  (0xa99df56acf1d0c2049ca8b8ba3a17,0x800004f2ea2095081d2229e80068b016a87406b1df90862aebe918d1929428cf40034380ae872137db493d000d0a02b26d36c3af94d5432e0fd19f88a7d14507b63de631c12661384c400004943c0a952c21f5fcbea00000a240000299b7221f25bafec3952e9a4f0000951af945225576a0312),
  (0x223e2ec41926542951857a8e56531f2d8,0x163f3f7ed40000144eb910312df7f61ac1f4d268800498ca68800498cc100093164d1000931f6cc9425694a8aad24d8215912e6e000e840ce12ab5439917f5341a94d4418848b8043c31696a28454c4271700931888004343098881249200001223062122e010b0bc3588f1952c22a62138b804b3110008485d9429317533d000d2a02b5c23d64de97a001a4c0689c23d64de9a1208bd110e0bd0ff64),
  (0x223d5c3f585843a2471e1e19444629398,0x534031e010b000006cb017808000d9203a80000c3f008c08000707012404ac1000040702956005d4804e10000e0602000101409c0713061110008060617200001323095000099100001310c440020081b78a91e8006bd016ba80baed00904ab402193116a949e8006b5014b8aa9a9e8006b30175dc52253629916b3330000048c22414),
  (0xc3ceb0cd46597eaa66bacaf46,0x850deaeda339a0234629f8953110fde71baedbc8c66be131d633497aecd8a1e89cc3b504dced425c3b51313858d246a86cc212768a6453eccb0d7def64db5c85f18d4cfd043b3a32579cc8f97d29cdce7067a8f9),
  (0xa4c585d8af9f3c86364a98512e3c7,0x1420003cc2ae7bbb271485149eeec9c5225ae1c86c93922210001f455106b77b7304525141033ffc0dbf31565b1eb3e188a544d96c6aa156a4d51838b1c316c29c6241688debea5483ca34c09cb6f005ee805c1870400010508c28840040c30b6b068a21001010dc73b8249cb6f005ea8058186c8f5b2a119a2782e21e69),
  (0x307fffaad6119433012d23c854b87,0x12a3aa91122edea840007bc148c1bc0160d0056ada8964c20003da0c60de00b05802a4a8b85b31837802c1200992a1002cd05b7802c0e00b0c4677895244677899b928884e4a53010013ca2c17fd4b972407271cf94d0009d92a864e598f1976d230ff4c24f9000356999a20068606b4a0),
  (0x87636a3c3c3f3f81172f57441e1e19238,0x8ce8000296604002798e86f7df4ca55c634c08004d31cd02dfe1e96518a04400004eace5b77793ae8a8519527e3526f030448bdc84815ff92629e6dedfdedecc2634c0d10037502b7820000844182dbc01623005a2006e605e17831e2e000009685e40000274400020b048574a928010014c9f5007dd596232753ce8498c382d3ed26ed89),
  (0x4fa4731e218a4e454d2b33b6462758628,0x290001f98155851b0d6cc00002690000fc40800022a168801a7c04c32e3497c0007de060f9000824130a3621d99f2ba5d291117b25f00c00056c0001f4810000468992a2acecfc0007ce04ddabca815334400d260233668689a20069101306090f324f29c15e3529bc056e09f1f315b7802c7600c16de00b1d802f5b7802c76009c2eb4484d10034480b10dc1a130422a912261a20068501510e681de9249c508004c8ce5e96ea445f2),
  (0x373a2c49b43a302e272b33154b63cfd88,0x138d16acb440845b5a18d99524b31a86d864af24b000004d8dc6890399512f8060002b68adbc01669005a2006b901576af21bd4b2598ca8cd8f6233e736a90e1a548e6d521c34d5a3d5e764973347ea2a51b574324540e6080613e0c00049c2e0d926a27c180009284000092868926a4000026c5f018000a6700003f70200008d85a2006a501618a7ba9917c0600028900000a240003f5030000232168801a8c04d4ed089),
  (0x67493e401e3c1e444543658268754a268,0x2000013282d10037080c09acfd73f000215815510d426000085207182b4aa80100144a34fa7dd4f407260000f520247f9685417dc99f018000a6718298a9f418000a265a7ccefd060002975cc8849800004c42d10036680ac9aced4f8d16de00b3d802d100365809a8869934a7800014ce000079b0123fc754a98000144d20003cc80cad417d899530000296caf985266985be3292),
  (0x875c59640e203d47373b6bba404053608,0xa9384000a2692e896a23f3bdf38e91c0432310e515951ba3990e348c31b1b0296647bd0a0212042268d6fd8589f33f44327360a18e02920193020000f8e020404c1120560000306a008c288200223816dc5304410011140dc9f018000a67000021c8110b059df018000a240000289000086e04000029c600000a484e52fd060002953a7cd6c00010cc0e2817554d20cd10037280accfc2d99c182dbc01693004d325dc9),
  (0x8833272b332b2b2e2c2b2e4e572731348,0x20000134800009b1000013109b26438c0a50eec19f87b3cc5e574376486aa396dba4e1431b6624fe662f2b9e1b2476c21eaad21763b06180e672795c7f5921b610ee3e90a1a4b8381f3214c7b770071849da5048531eddc01c2179041c908d0f40f9913a38acdf5ea4b26e9ab358d72),
  (0x1f5f4d7a4e265f1a212b4b2e191a3aa68,0x2e1f6314400004a8be0c0004a8de2a749f018000a67043675494a6c0000ad9f418000a25d9fff3f1b3f418000a5d787aa9674c30d8b0165f06f005b940162a1fa8f9da616b068a598621253986277bb28000203045da4dde3d231938e8df5ccf5194235f6e888e14206f3780927c0c0004f2f8180009d17c0c0004cc2f5763a6732),
  (0x301e2126291522598a403f3c751b31388,0x800020c643289b36abd290d7d72528fd4138cc8c7e8d1a665dd413c8140484d100354c02b53789a6dd2292dbc01701005a2006a8805653deac64e4912a586bae2a78226681d6b5ea6a5e63267dc3c3892b0c525b7802df20090d94643fa4e38e5198e0a816c0fc7a76b20ac074d7af0d790),
  (0xd859ab7bdf15244c994994ab95a97,0x526de00b98803472d75c4025188c905c14100020705d70ac2080010283710000129080004060f0c952a4000049c2000100838000027464325d5132ac4a092a1e892cb32ac03d9c9425550e1b32fe798f0a9a6fafa48a01ec64a3e872840669886dcf1936542b73c64d9),
  (0x2108094500f0946a29158a6c41a0d0b0ba309,0xa608008b85b9e066a171e942698200226192a089159d100366c022fe40e8fe9a02a31d2c0fbff92544ce309f33cd934b735f114c8964a319b237f156ddf4c96de00b9e80315b7802e7a00c16de00b9e802f5b7802e7a00b96de00b9e80295b7802e7a00b211370f1581112a1da852d0fd12d3ff34d2c94d6de00b9a802b295da08d28d598a5eabf9),
  (0x5794303a76934e2e2b3a276b68395c5c8,0x2844c000289417c64c42e9428600014a85328ddc01d1c0616ac02def53cc6bd63286e7928d3602aa7ac22350000049a0b4400db900c8c58699258000026c4000092c168801b6e01364f536b28000028984a5ba554ba65598cc27cf9a65064df2a4ed65393461ee88c141ccb26490a64dbb8039980be646de65aa50a64dbb8039880d23236f32d5300007c20741a70a400003df0200008d84c9a89800004642000c7280224d4),
  (0x64614b4f3b2b2d683b2356c6212925248,0x40000495020001e6c0520348a460000026704001921004522a111800056cc7024e2ec91850002350549f3e8991a0521ba1556334937420226704250af02d3088c0002b6000045a0993e6e932140a4374208a647a4f9a04d29e0000512845100d1f3529e0000528000052800005330898000532000014622a55024c1741e0499611d6f533205975e12508ceed99),
  (0x754b445150447d4c775a58f61b6c863e8,0x9c088004d34d308c4c96b14367748a6082202805df4c67b1830856bd602c36dc4869e2cbc7460ed7c5db1510f165e3a3076be2ed8cab53849adf11654452429916f7007d1af66e2ad98606671214b07343841308b6d8b9e0c000ad82a3f5897edc4a242ee8ce28de083cc600a87416be25ba403e471100c8786a84305b7802f3600bd6de00bcd802e5b7802f3600a56de00bcd8032b164d19f9048c01c09e1003b780d203c4003d080bae0be078400eda02000109c0bc4003cf80dc25c00000f3a02438),
  (0x44264c48212b2b33f32a717950789e558,0x2200019630045969a2689d43a24a40800492395ddc8cb29020012b48aeee4659a8b0de244bdfd1ad4648738dc38fa5394a3d4312ee60b6f005f04017adbc017c1005cb6f005f04014adbc017c1005a3f68de6904503021474100004060b4400d06802c580f949094000020105a200682c01532eb2664400010f0d01e0ec74e524800004842000026c5c2c31be7667952b9e180014a00004b880000991a058637ceccf3000012a222c6691003022),
  (0x434549a4c9a7ae35a554e5cad9957,0x218e526493c8003d702d52641783275b03fb8f4d2d6ad111e39e1124eed1ab06500032ee008ae229587a45ad6f8c89f9ad873a20000468bc8003c702878e5224964bb465fd940000144b159326eb8d2aec1ecb0adccb56397705245ab5e27abf7337750),
  (0x291384c2e1309861080f975264f31118604b9,0x1d40c000a268e6f10814cf50300029747bfd6add30af4fc89926d2d6d5005339dad15124f0c785d6535db6e0e34534942007d606728400fac0c650801f5817ca1003eb0320400fac0b118f491ddf2233c0e194250f08a00022d05963b6549100001230d000004b43140004560d82599bd9200002421c9c263c3de94c880007c20669bb3628a9173ef8114ebdd3b04188c35bf7b146b97b60561b9aa9973da11),
  (0x7c70298a8561557a262e5e2b2e3a406c8,0x1cf60004620b9e300026c58a13ed4ab33a600002b60000f2e02213ed3e3329704c3b6990a64dbb803a0c02e98c0009a499f9b2c4a14c9b7700740805d3180013ba552ff93300001210b0000109c0adf73491d1600044a0ca3f36909464c00014ae9300022306363ecb34b34b35cb459125b4e8b6e53214c73770073a80561215124c56e79c63255ae126e63a60000ffc090c2a880003fd0341d57f49cf0c000a67000004d887c50d12),
  (0x192b291921768b2e302e2f5c789db6798,0x4ea45d275c2460599533091816667485514c7e51249cf0c000a670000201c04e1b3908ca750300028972e9900100a02cb4bfc0ec54dacd972b0d7321709c34f8a544e13869f14de8048d7b9209cf60004760ec0da46bdc909cf6000472080002390460a235ee4880000904173c60004c422000010dc0b108d7b92400004bc2e78c0009f1000013e2c000043502ac2549165cf0600056c8000ce2802296cafdbe9),
  (0x4310148ce9484e231e371e551e453d298,0x3cd4aa3aff535038cd984304c400004820d060000105602d100357600b8e400004bc2000026c5cf180013620000262100008290168801ab9004dc2a73c180015b927433f68c8c000154ba54e1809a57e73e12ea70b84c0000494385d9490611d6b973c80081b015dac42b131126b4a519600009e6322826a0000134bb69ba1237253763d9),
  (0x8725f2b5c9532935fbfb552652a67,0x9a2006b840178755110d10035be008d7d34800004f25f97784a4d8a429aecfb76583756732fb87e0249e3a8e7ec85dad5a07d3301694485324ddc01dae01910001222b9aece9214c93770076a806440004b322375e4a499c64a8fcdb26ed6ac6d6996d4744befcda49278ed96432),
  (0x4c91cea595b91c436179246b673a70298,0x9cf180013ce09b9512490a64dbb80380e00ba6300026995b2bcbad952485326d3dc024450a64dbb80380a00ba63000276dfc631d3d32648531cd3dc02594298e6ee00e018021768aca649324298e69ee0124ba46000492379d8f783294c90a639a7b804aba460004ad2508008e4178c0d76a34e65028062a24400048c2db4aa4000026c724400048436305ea89800009785a2006bbc0178b6a3d9224a8f8233000012b0b4400d758022237f44a68a49b9c01e02015585251e8cd22000259bbb8e900001250b4400d72802e111d47248b0a4a9059),
  (0x421e60434a68bf564b297742702924d98,0x13100013236a76d04da9c9c13000009984000201a0110c4753100013ac95391626748c0009141a1b1dd4b1d230002430400004d8c8bbbaa2600001362000026a10000802805a2006c540180b6a2693322000100300892a2a96ccd100362200888de61244852518ccce5080089e05cb9640043e80cbec749d2300024e11c6852748c000928672840044b0322e76a4a4b6a1f12e4a95f733494cc20097194c420097174a661004b8a653308025c5dd02dde9e9),
  (0x527994a0555350a0387e524d19b443458,0x139e30002721900400cea4e786000518b0e98c0009b85ba0ba6b9e18001422000014233a6300026a1d723fc268446000154a000009ec168801b3b0044aa699867a81800144c2dfc91a7bd3d40c000a545bf9221c2a621d3180013a3a032004a8446000154a000009b14cdc308026c4caaab5c668980bfa1cb65a79e3000279790007a3805a6fe86e03e99cf1800134c15c14d3ccb9e30002768970534f3308781c930000027a1000013382000101700b4400d938030172a9a2006c940110c8b524c40004d8c2d0d0d),
  (0x7e59974448231827854c38262e305bac8,0xa2608531cd1f700a500000a514bbfe26c000084840003ddc0219d532300000512000104d00b4400dae802f13ed367900000a514bc0b26790007b8805a8a6fe93ab57ba4d0b2aa4458958a92a66480400e2c803010008317492a5e02cd01000811976bff1e94c32e176bff1e54d322989464996534b90d4c6e0042b5dd0400010350087006e123f5909cf3000247813c0000044280800308500217091fac8),
  (0x148a852772b8a49c2b360c41e114127d5b369,0x68da10516990981a8c2c851d89f9fd339e18001422400030bd00203ad224a75030002994966d5a102c8c02c413da7a8180014ba3dc7e74a99ac326a4a654429906f7007c4805d7d5171e530000417c02309b71385c9cf0c000a3160000203040003e0402d1b9e18001422000014230000402080007bf804652c29946ee00e3680339e0c000aa51a2006d940113e9f6885320dee00f7b00cd0a641bdc01ef6019214c837b803dec031429906f7007bd8051c260403e9),
  (0x1307507522b1a09e1f139a164852e10d2cb69,0x14a2a219a4c807f5ea9000014a85328ddc01ca500576a0be04d2085326df70084680650429936fb8042340318214c9b7dc0211a0183d0a64dbee0108d00ebc72d5bb3e5000012c800041302f30aa400008a4100061b2004427b3c95010011382fede662fd987a31cd1682e7d699273c300028c58503b3388d441ca400000a18400020fa0168801b8d005c6485399a258119cf06000568000050425bdd7882054798c000014e25bdd7882019e18ab4b2f2947e975451b18000083a805a2006e140179b1bfab613a88a8980000284400020e60168801b83004b9f5aad9350231),
  (0x6da9d18629385b86703c5f2c41403f228,0xa410a64dbee010b300d58e8a32cc93429906f7007eb80400009341000087205c51aa6a95cf0c000a59a14c837b803f5402000049608000437034146a9b4d0a641bdc01fa60100002490498794c90fc09849566f0808004310372ca0000111c080030f700235408000a268020014634040044502df84b2f0800042b020001f920170a4e1b3c8003f1c02db55000012b0800042702d1486f652115ae6326c600003f040211955020002896e9f27b408000a5d7321b264703591a),
  (0x199494c8453bae16d85b1a90ab226218ce639,0x4e90030ef2680bdc00000739c012de4d022e014400000739401cf004ab002d8d0025dc9a12080002196010000827806d0186c42f519080002192011c0000082680400011ac09821606829139e3000261042080400e6f803010008110180400412c02db7739649c39273c60004fc2000027e17080400e6e8030100080f0180400412402b4f970e7a161173c180015b5000008ca04000218a01000622a00420875e164d0498ce980000adb0000097c1000080b0168b2fd90e92f768a32000025d0437227f2465735bb8c29936ee00e6a8035eb3ad39c903c3124674c000056c00004b2080004028086e3657d451c3da71187aceb4e73b3119b91e7830002b640000fdf008a74133d6aac479e300027c62a0875e16507f18ce980000ad8410ebc2c9c1e31),
  (0x990e248a0fe1cacb4aa50ab5122a7,0x14444f029a31d0d5d7233779c45a766ad6a222f4ee3b41bd1787123371ea595891bd448971f1f937b3bbf5ccaec682f7d7b2910c1884fa9142d6b8317288882e8138d9c889fe712000013c99b5be8142fbc0ba450c3e3ec0210a5515d8d8acba078f7a80004ec34e8cb758bf92c9bcb5bd5624b91087b2799a8e5b3d68a6e08fd9681bfaf05b6b4649c005802f1800c6500),
  (0x93c53045434014225071809e2b33262f8,0x920a72138e010a2956005ba200470984135a5410000a57d0600029400020c50e4f005b9e0060668c20a4e98eb7de659772928de1f83e418e018b752135905a39075172bc3f07c7a3a331acea0b408cdb427c680009184c1b466da27c6800090840000908585864344924e508002645f2a00025c66efcf3106529e000052cc10004f2f9d00012a3297674bfc14cf6cf7c58d26bc6389426cf30fd441db24cb29350f1d2),
  (0x4b6b5849486a3e4848540d404d6a817d8,0x23189dc4e39bc39dac6000024c5cae106310e0ea61091488d117083188707530848ce4bb2336ad43df671254847c0ac9d0544c8a480004ab7ca0a0231d25460cb193bbb768e966ca2244caaba9c20fefa71255ccdc939254b9748951eff2347a826661a27463012558016ed80161812821c9e00b76400bde080002061829c84e38040c2619428a000404308b909c7008084f60f74c914500021c61172138e010e3608b6ad64),
  (0x3d7d530529999e4299495555f9b57,0x17104d94400004a8c2380004a89d96f4b06201bce4a8984281ae1665613f8b2330b71fdf5942d5a338d95b99357bba2787582491c3563d1948c3dd008662eea12808befb245240002461a111ae9ac364a480004842000026c72733f437ea50c6332cb3e9b9),
  (0x3f6320409e2e922a512629192a5126298,0x15c0978c00e540cc2890002350630a00046a0f81c4603346a40000262120c267d4e980000ad9d08c8e800154a000012908a9c3612ed4b80dc894d21308bf8e011583120004560b9d2de4a775323abf26b0952ba4880014b4afc9ac26190c485b292cfa6be14c73e8d24857e4d812a5844c00029695f93604c310e7e365259b253229),
  (0x8ec570804d14ca9280680c03514c300e8451345ba,0x24b6f005ca20062b6f005ca20060b6f005ca2005eb6f005ca2005cb6f005ca20058b6f005ca20056d600b94400a56de00b94400a16de00b94400adb802874c002e2362a69330cc44950c00e908000e9096ca09aa1fcd09301801ca18c88b80245426030038c31fcf57664a6e7a54b18026c67273d2ad8c013638d7b66efc2295080002899a00009919cb00004c8cad7124d0b9cf2dbc017218011436184e28288cb4090bec3f929c47c9aef9c4674223803b220e82c4c5246589e47a83921cdafeb9bef02325430039b029a5a8092a1801cc8114f4d9204978c00e5c0ba4c1eeae520),
  (0x3dae0e0f7a6e66051047bdd5a711d3310c839,0x10000ed82300000e2a020017388013824a86007641000080414a8600713014ab002e6f00260542d04a8600711010001c440453b5a27c540004d8ba307a54f18026c5883dcd97c0012b0a6430038780bb518d4924f8a80009917460f4a9e3004c880000991845cf4a9e3004c8c1ee6cbe0009485321801c3407637e210cbe228000ad7460f4a878c015b422e7a543c600ada4e43803a20be6a0002797466f4a9e3004f2f735729fd001270d35dacaeec534e921c01cf05f45000134ba347a54f1802697b9ab953e80092863f19bde1af5cc5f49cb1c020a19d2438039a0ba347a54f180275ee6ae54fa002461d77e77da0c908ce8140009b1620f7365f00048439f2c387649f390e00e482e80a00051337c8700724144a860072410001c90473836c42a5f490e00e382ea0a00052a6830038e0cf535650b91399ee6ae53fa0024c5d776b46d1d393ddc9b7bbd1182339f21c01c105ee90e00e082950c00e08200038208810070d9493a721c01de14cc6007784f6dbaa6aedf974e43803b42998c00ed0d2adbaa6aedf9),
  (0x4f276c6d8181423c3a273030354c6ab88,0x485a7802e9100232d3a09ea88729213dac839f00097418c9bc014829150f6b20e7c0025b0626f00520a4a6800026c672c00013638b39dacf30b94a6c0000ad800002896a9c4113bf66846953c31cd159b793190e9af3de8ce22210e72ab580830c649d1b4c325259c9e276a942d643c665dc8a175a05095c464af002e77002eda3402f80c80000b9d400a8d18874c8092a1801dd052a1801c5c052ac00b9cc00a54aaa2511e40),
  (0x27566685342e303a30303c6927302e4a8,0x8d70b0012145d0e00babc00d61600244d63dc780049d02a078c2c004930d63dc780049b02000026619735e773291a6b870df16936b47caa84e616b47caa78e4be847c4ed1ee3195b4c30446d2b65ecdc061798c6e3b4d49794118ba1c0174d801171da6a481b88d0c7e43364a1b4c3036bd2a6698606d7a642d3c0174980130140),
  (0x8dd829760e9275b4d7665ba36,0x72072b159b04480d4663f884db76dfddfa64b106751b3fa012fd59f048ba7388c3f29237ed9aa37ed9b502a23702a4e2f3ea32b6a2b92d776af27d54d14487920),
  (0x413e4140483767a740430b17313e59208,0x2338cc1f1cc9ebc62b0e5ea47aff2628c97024ba5b1c8898a166ada9533dfcd450db9d592241a8e75c6b4d82e0841e22511000448a4e4083a5ab4a28629b6434008e62a9b1b2e3400a58dbb4dc511507d2a34a2389c6952c01454aa2389c6952c0146585e0678800009685c1e44000012b0f06ed5000009984000029444db0d8d008009),
  (0x6a88643a4e484a35692e2b332b33324e8,0xa339261360089148be6d9f5f14a724c46c011cc22600014b09769991f23e69c9311b0045307bae88c5a7c9d6b4d93922a6119a04ab002f0900299142000045609d449a0922000045208828934124b187bb27336d94000014480000508bb24190cda4dd6a551fbf99646920afa46b75a9544dae6591a47cca93add6a550d779b88d4f3e83992c000013a37966d164d2),
  (0x43312194c8ca2e935d52a52997277,0x14bf0b824800011382638ed80bb20f618c35992dd5a4eb030f2254b030f22626ca2106db9f9b24b000004f8dc757be997820078d0186aed6b2f2a94bb5acc04a641a88c7e925e8a6c430ccb1c74bd649b5ca3df294d5dc523d64),
  (0x5d3142303314548f572929263e254d2e8,0x512f0400f7e030dc951daa6695ddad0a4ed3000012c9d44751494932852547eca755d2077c9b992c289e0801ecc078b092d75f488782007b101000013a200002721504fdf2549e0000533252c5298fa66d712b600536b894b17a985d969baca3105822d982a769b15c28a12538000134aadd85804c9fafeb672fa9),
  (0x8a4d5352581d2f1b1f3b67646b702a2e8,0x52484dc01ac53ae4bfb4897ce8ea56180431d67521b203dbdd258886c113cebbe80725c66893a98bd36011a3e3694f139b5ab020cf1c5faba8278dc405c02000377808c054403c097804cc12e0000041680cc270c81a87298b48fe0120d00ac52080024a19004012b82fd46a544820009186401004aa0e8c13a9d3000015b00001210e255b51e49914952c29655aed7bd7869),
  (0xa4a696042ad71e4cada143eb23b47,0xf800346c0324c3d128164d4f2bba5d33e000d17008cb73fdad94dc84a3804042975c24f4854c70c0309249b73fdb992257093d22d32585074495786684931dd8d444ca11810449026e672a824b19a684414edcc164400004b235619771a49b6468f5637f2),
  (0x4b994e692c3569265f343a155e6142628,0x88000025c4b583230c94c20004f330080254670006920636e77c0d6d280000931196ea07aa5e62f87005f56004dc355f915de23069c361a74939528992a45f28be1c017d2801358a9938a2f08c33ba0019145f0e00be8400ad3868ac292439193d6f5dc942b38e9377811182070504000878610006cc14704a14100021a15084001b105c128a800008585277f6d2000013620001090e1807c112),
  (0xf8815293f6a1f98580ccd56b9c217,0x27000027671942e00dac0aa494dd1e66f1f97892538f1edeb2a163c7b7acd43c432892853a30d1c024c5f3377d2400002444c3528c94a14e8c347009640000294bebd839660000249185ef23b29429d1868e012b32f48189d988c1744f80035140236aff949242bad9b4d939db5d856f5340080216190ea1083843a8),
  (0xd18415ca3ffdf7194ba5c6a213545438,0x21812a00c16410020082605d30800011b823040080208819888e25190002410541cd62e0f8ff00129900ba54a9000009e632c00013a32100025e18cb00004cc2e6b1707cbf80094b805d62a9ea69000013634a320004b42000026217358b83e3fc004a54032da7864c6580002646420004ac3490d936269464000948687358b83e3fc004a440338c6d2908001270c65800026c5cd62e0f97f00128f00c86cf9129c650b80377028925377799a4200048c319600009e5d780bd2911de1252e3251fb9a999b25190002545f00da400002697b86c9912),
  (0x9d3e651a23dabf54a499d40a97237,0x9cf300024c4dd8f86cca74000091115c43ee1b4cd938e000964558e4924e798001248c5b70256cb66e3800256916dc095b3306200002445853a94880009652e1ee6a4985b493094b928a91ccc3ba8976e87a5447464954a4a9082b32976540efb4d36936480),
  (0x2b343b59433f3f421915464aa06f2e4e8,0x4a725b315908f72ded7d61c8b051fbe6c442089000009a42db43356f7d4626baa803cbec1a5aa325cfa5e9db46331226a5625b6ff27514cb0ecf1e68e68aa325c8a08b2284e798001270b80645111c00001250bc66aba4e78c0009e5cf180013a2e798001230b8c02b8494d3000009b10000242111494ff193bae1102eaa673cc00095119bd54824),
  (0x615150242149393d24483f55872528148,0x22000004e8c410021e171537549c40005332525a01d099d3000015b3b1faae85991faa6099843555895100004eb643dd85566000025961a14e9000012488271892314a5d3199cf82b1802145f39a8a20801062e7bf3e9239f056300408a86c899294e1173d2afc600a588200432a345c9633186a86fb2990e4d6ad996ca0),
  (0xcfa6d1b044c168d8665b10094470d12c64439,0x9461373d2afc600a5849cf5c000a594e1173d2afc600a573c3000295cf0c000a65cf4ab180212173f00021217177d8507bc13e6339e95630041c2e7e00041c322b57d8802b4498ba18001050a600c01050aaa7aefa95cf98a3366e4ab98020616c9dc001030b62e4ab98020616c1dc00103085abec3a637fcc5cf4ab180202173f00020218177d8507ba9c8633a180010e2eaf0f40e9ce44e8a558c010a32746a395b0e02248e86000418a7b9fa23070b4c5480000a59530000295d14ab18020466a0313b747c3198ca7af9f57c7f4b514f0e7c2692cf376bce2206e08e55c6f9a9246381ee0800021704000205046138000040608c5c4410020105ee8d4),
  (0x3a9e88a1853ba04c332923536866dac5ed1b9,0x12a484c1c0229901002291c803ea92e42470071d0170800e3a03316beb9264ab002c46800862a1233151110424700717017b9a95418b7f802439005cb84ed2000013cb9e3000279821238038a80bdcd4aa0c5bfc0121b802a12b164a51a1d691973bb1e975b27341091c01c3c05634ef124f821338038680bd091c01c3404dfa55a8ca7042670070b019c109b80345c02975c654b574ce7e00040608c0d8000161ec00540dc34139e9563004020a540c01008295030041902956005879001490dc34273f00021e10000878400020b8110000b0ee0020370d139e956300434295030043429503004150200004b8a5580161d40045502812528c269578300513092800051329c229578300512842540c010b0800042c2f14f4e04b2),
  (0x2432ceb1969db1bc850c895522a170dc8a769,0x6d798b9019f62f5e719e848e00e7a02e42470073d0142d3c0162bc004002c578009c1380000e76021025580162b4005c709504260e01150a9cf8213c7008a860848e00e7202a821307008f85104f0058ab0018cc440000226173d80011308000e6e0200008e852ac00b1520026a54a700002798cf00004f2a8213070088854e7c109e380444304247007350154109838046c28827802c53800b8097aa73e084f1c023c673d80011e2e4247007330170800e6602f3628f7269cf8213c7008d173d80011a2633765b333e05f490425550955109838044434020044434800344e008eb798f44669d7e8205328bb6cca815a60001c9404b9a84a821307008910e6a2721238039080b84007210160c1274),
  (0x2552435e3b72a1413535141e192a4f268,0x482194ce4a600c010082e4faf37f59800004d2370ca35253b48600a44d000b8d1549ccc00008d158b597491ee6c12c53ec0123b802de044e4a8800014af735904d16aff802475006763371203300002391501c01329e271a7fec69c8879f15287a4460d942774c7e89d31fa49370cabb2529e000052ca494cea7667860bc9b2),
  (0x1a160603a922646e4353be1663a1e8f51ece9,0x91eb6cd8d3152e78600052b9d846252f7b996810c78faf24a9c47bf2cb3446525129c341c02895251394341c0289000024452a00600a2510994107009119a09d95c7fca9289521a0e014a9a00300529f5680dc2dc24230a88fb70e3e889da0d4e9ca0f0b7a8c4a30838047288c206011ca600c010983699fc90c8f94070076d017b9ac847f000923c017aa03803b680a600c0108835e01a78c894300522f800550c0148be0014c018020f06bba33d9917800058db0011851020047430922a2e2204008d8648a921000008c85095358b0fc02485005c229dea95cf0c000a500000a640001170a12a6b161f80490600d0453bd),
  (0x1009466241c209007770d4eb5ad86b399b329,0x2b1a6789270d87d1647b766c23ecce692497240217004c924b92020001c2a014a860070a8065fe89f4de4092a060082e057005803688d23a40662092a03004520a40203f116e5c412e21040303dcd6423f800496200a600c0104c0940e95944da1c692e29d888000097840000904173cc00090417b9ac847f00092bc014c0180208810000243064105c17ae432961de8929289ca1a0e0144a92894e1a0e0144800012d0a2132820e012d0c6000d43802a0998a749b643d3ddc71ff15251394341c02954944a70d0700a50000256100000a54a80180295099410700958630006a140100000a18690629d26d90f4f771c7fc694f000028448000025214265041c025218c001b26011091c22f36acb576a4347085cf30002521490e7a65071c025217a812023728401cfe116e630c9c2e7830002b50994107009385ced4d56b75bfa65edb6cfd2866d71c001250c9ae380024a1429ae4ca0f380494284b5d283c601250a6b3110068c4a445664f1),
  (0x66b992192750a46a9971eae9949e7,0x29991c2c5a864d122343a3bb323098d0e8e6cc61291c4a84000275921ecbc6b30cdd4b483f34689084fb428cc00004b2774cd2808076c124ea5cd3256a6210bba8a1153d09e1c02594dbf5e929c3645c93e494dd0366451a368),
  (0x142a9e6229252629402b3314191c2c678,0x12925111c496ebda50929e84d87009e61253d09b0e013a3090949b25000009a400004d8a929310ecabb3a7408a66f80afc492c77137594d463e597668a000432f007c49283c34809191f6327ce24f398caa09d32a85a099545c28356e63a400002744800001330a84a3712),
  (0x22130f8690d208b8d4c2ecc928f4f225846b9,0x10b616ebec483bd1c490b1e757f3998b8692305bf802cb6800a5e1801f67105086412169e00b2d600200165ac004c09e0698253d0987008341535cf4279c020d060f094000020b05ae600082c118a5000048c30960001230a9e84c3804120a9ae7a13ce010482a8d4a1250000a252538454f427e1c02846538454d73d09fe700a11545e84e38040e080001210ca708a9e84fc380528cdc3d8d461397800052c67400014b28c26a7a13f0e014cca309a9ae7a13fce014caa6f4271c020506700004b8ca309a9e84fc380518c6d9fbfc9a500004a8ce4138cc94258000498c10002010400002995251487d994f4261c021e1000087860c7380043c2609c424a12c000259820004342000014a61ea890334d50c1002495410400926008010b0b5d06400858541386c94a000095920004242d71a0b8d19),
  (0x331920acb21a2c6e882e572e27344e358,0x23585d9a8633984fc3445c032124a4a2307f0e0124b9ac7ae0fc004a7600c4b713f199525108bf870095839ac7ae3fc004a7200c0d92a09dc5303b7745436d55de924000026c5ae0c00136371c6b1c653a600002b68446000154a6345dacebf652319b45b8b3ccd7018002b46332be5423999b9e5e26fa6af3cdd4325931cde1118e94000014489d1b40e6ff2621baa7244111),
  (0x69cfdd7b73736435acb31a4148534f428,0x1422600014224000012508808ba91494460fe1c02490400002997358f5c1f800957c018a9fee413494422fe1c0247061130000a260e6b1eb8ff0012ae802a71af77859a4a2307f0e012e2000014a5eb2776b341cd63d71fe0025590060de11ac4a839ac7ae3fc004aae00b8f9a336cd251183f870091116cdd39d54c00004b233f8d25251183f87009585cd63d707e00255100629d93984a928845fc3804a4307358f5c7f800953c01838cd53cacdc0365148400095174cf274b242000498c88ccf92a4e1000289a924a8ec5b349c200052cbb5e34baa6000024938eca8db2),
  (0x892004856242b97a8d5e9703220150b8a6759,0x245251183f8700931525108bf8700916040000299839ac7ae3fc004b0200c9d1282499494460fe1c02444000028972084b3994faf914d9a1192b060092631d93f24a602004ac2c92cde56661494422fe1c024081839ac7ae3fc004aee00aa1b28800009115250d7460ff9c024215251183f87009085f0a7a5380002595250d9c60ff9c025c53612b204a49525108bf870096c1a0e6b1eb8ff0012b8802e5593f63328a5583004aa95fdf50ccd3168568aafcdb249f618361cc90eed261f7a992a018024f0641c6097d108254030049a0800012709af06824),
  (0x26140904a4a356a125b96effa8640234feb39,0x42822e39ad92f6e68b14cb343bdc390b805fcd8c950600783010600605f80978600781011cc1000043d029786007fe060fc014ad6001902a14238000484220d70c00129833042021696b141f804b2e00a840a8a114ab06009714a806009716b92a1980251052a0180251052a018024f8142d4d6243f0096540149cdcb4a11c000254400009516b8600093c1000024f04000093a0510b4b58a0fc025930043c20d094229560c012629500c01262d7254330049a0a54030049a0a54030049b02000014a85a9ac487e012c88021eb2723b34a695603005128a4a1ae8c1ff3804960a9288c1fc3804960a9288c1fc380499029500c012220000488b9ac7ae0fc004b1e00c553d721eca538452af0600a5844c00029549435d08bfe7009241525108bf87009241525108bf870092e06114ab060096611c000259839ac7ae3fc004b1a00c1d90b3e80d34229560c0124c23800049307750a3f8694229560c012b08e00012b46ba851fc34c9500c01244088216a6b121f804b0e00c4e26b8600090410000241040000971146a44254030048d0200004a8a16a6b121f804b060087f23a),
  (0x566cf6b6aa502a5a6504a8c50c1d7,0x25662a54004c2141288877f6d29820009e6604008a85fc03e0894d30c4aaa1de645fcf380c5318601a490cb35a69d91db69d0db2a6ad56d138e75c494c080114a6b750c4194c08011b496ea188330caa12c65512ed7934),
  (0x303a2731356719333e8a851d212439218,0x4374776eee79264432960a0022308e2715b22446da9c947490dee8bf382ff2a470052d48005d69a6e66064233c1030940000116823165000008ac1346a532000134cc10004d8cc08011483190c7f53200013b3040013233020044e0d2431fd946833a41f93c248427d6db6600002598b9fde908489c12),
  (0x8c612a32860ca5486ecceb17b8557,0x11400081868a23b984d5aada48a19d044a8a19d044c1954500caa42114ea9ba9c1712e4c9e0d335dc068242d3c0168f400640b701a1000079e078144cba364520100254556da2d0ddf72592010024c6da56c60f0e84544c0006b3c01808cbf1be76f5063acd00461c9713aaa7cb51),
  (0x25a854b051f234ee33218cc28403223c30489,0xa11c00024a150481a31423800048c2000048c2000048e0b5c300048e08ca1130000a251ae600083c16b86000914122870b55422d71b00052b5c0c0014a0001068200004860b5c0c0014cb5c0c001462d343336000082c189804fad730004120b5c30004bc2000014a2b0c864d1635c00207060c6b80040e087fefa814158a9afe1335c30004a421ff9ea0104e2a6bf04c20945944100021a1504a5340001363380001349e4471d4d00004c8ce00004ec293700084865c9be49bdfdb4a28001050a688ee612),
  (0xdbaf5a4872962b66656434cb93337,0x508b0000991200003d2809809f5284d80004f3300801310ab3c18d426c000269a6010027c75c7a80912a68cd998000d91803018c6e920001b210043c193c952a7d413cacd354f1262b26cc013a0a6ff30c50b48895783021280000299a5783021346418ac6cceddaf1919d35a8a125194365bdd66cbb9),
  (0xa1724854466e624e4b3c3c3a6a1d594a8,0x28c9800028944ab002d5880087009b92eaebcd9c51a3000052a2abedbb976b2fe3b48c9b15f560a1b3b4b911e3d7bd05e67ddc199de8cc4a67f382586fd98946580002646366a5a376458bf51400002798f315825c2ce74ee32e445cbe3a6011dedc8c8c42f75973432e42b18f6901ad57a8c44a407e30358350629fab82d0379e84642d3c016a64004002d4c800ac09901b704000105c0b5cc00105c0dc242d3c016a4c0046038),
  (0x5ca2ce4b110890422b2928959902c23c8c539,0xa3e61c01f9040000295ae06000a54cc03004cc3ae3fd84f5267006da40172a67006da401f6f6968b29084254d62c3f0090fa005a5e806a95ae06000a500000a65095358b0fc0243d801a17a01b16f88d120fa3d2c198378bdc94dafa39a35999806009d1caaf15e65a672127006d64016a127006d6401000b57e0024a94a3260000a250800036ae00d0956005abd001697e31aa8ca684f038052aa684c038052aa684c0380532a6ba684c33805333424e00daa802a9a1300e0146289a7802d5d800d33f18d884ab002d5c800975fab929a127006d440154d0980700a6635f4e176b30001b4f004baa6e0954d0980700a50fa6b5399),
  (0x363e4c86474f69103ab09de9af83819c8,0x89d8874328a2223b8d4f3f2f9594491349a6089b506ffce294dae4ab19802954e214690698b8713a46a4a03c8f8a65b1991238bcbeaa2bb3c69e5b192f0c00f340adf802999c003b046d8517c03803c903b145f00e00f1c0c16fe00b5be00295006009841082e039464c0001462c0001a338014a80180282110162a9cd62e747ff001222c00a3dcd64e9f800488b00299806009e871ba4e96d1f30e00f040a29380300a514cc03004ec2f2b45ea59e54ce00db880299806009c85dbc8744b353c014cae0014cc03004dc2eddc48a199cd62e717ff001220c00a266018026a16e7ac9a),
  (0x49312a4f262e126283451e1e1b131e1b8,0x200000a24e1f56c41334a267cb5e2299229d53884a1130000a5838cd13bacca8b101664d56405a8114ca031422c00027468908001230ba6508b00009b100001363921000242197aaa2400009719a6a6ae9b6a1c1336460dd52460dda54a92a460fd52460fd),
  (0x82a1e6a8167a0cd635320d4664e199a8ea269,0x35c950cc01270a54030049c29506007990100000a54ab002d98800897cc95c43f34226000144a10d90c001250b653dfda4ca538452af0600a594d2ac0600a594d2ac0600a66536b92ac6600a65b34a866009186954f7f6933235c0c00144b64300048432ea16ad25294d2ac0600a594dae4ab1980295b34a8660097184c5b5b30e67342260001422436430004a8cba56b7334a46cd2a198024c61316d3dcf83ccb30c37812f44766950cc012cbb2bda4f15144658ab7784222e540ab7784222e64a83003c180b8389b288000092841b29309506007fe04000091843f24d4a940000ad92602004842eb4499c26afb0a2419),
  (0xf37359984f3a26302e26262b359be2be8,0x4e428e00df5802d428e00df58029506007b9014254d62c3f00920200499a8a1160001310880005b4f00119e3692426c00027c4885764cd12a5844c00029613600013a2000014cd2bb26689a136000136370fe7cd65322d57fa2b1134d693f1446536dfaab1005373769ac429ccd95e088494c72be8d94aed6871ce99663ca325ae08cd70c0012d0e8000079f01000b66e002a018fe89ae4a8660095852a018025614a83003ce80a558016cd400526a7ffc926b860009484000094840003cd80a0005b3300114f4ddc32),
  (0x5b3f5c9df78d2653192149192a51264d8,0x2449203804936928ad0557943c5f6165254d4319cd7a58a3d80248e801d018984a83003e98088212a6b161f80491b002d33ea400002645ae0c0013229506007d101000013e284a9ac587e0124640098083a844600015b000009d1000b6ce0022895724c9f504f5332010024615399c123d5a638bb6907831c12a004009d967ac9896cc3147d246d7830492a56b8180029695e0c124d6dfd56b652010025472fe85189e9),
  (0x268998212f37dbd1353a1f0d33302b0a4ab31429a,0x1d499c01a1580184d80004d299806009e7c32dd5278029c440033800082b014cc03004d3dec36a6f807007f50193e01c01fd4062f807007f50173e0700684e005af81c01a138017b9ac84bf000927a005f00600fea0297c03803fa80a1f00e00fea02e9445633292449203804bc2e424e00d09400b50938034250020001fcc060f735124b16affc0249d801054a490898000508906000068460060f7351253169ffc0249c801687e31aa9a1300e014aa846684d8380532a9a1300e014caa684c03805042a6ba684c338050433424e00d08400bdcd626535abfe00926e00699f8c6d089800051281d93224aa119a1360e014aa9a1300e014aa9a1300e014a2a6ba684c3380528cd09380341d0032afa7349d9b186b8180028c4000d06c00875b5f9295342601c028454d74d0986700a119a12700683200655f4dd2ab35342601c0299535d342619c02999a12700682e0064d113556d34ad20ad42ca95482b50b3224901c024c532018024c650006a02007275d53704a44920380488a640300488ca000d3fc008000051364956d2336ed77579e9),
  (0x51184c9d4da8409cb2591e17c9858b063e989,0x1214d5a42f0092c20060206bdc55bbaaec86a18424f4e13ac098cab74d2741c3091a2d9d5c7d9a76b1814fde28651c014e5a0018470053968005f1c014e5a0017470053968005ee8f0002360f7363f000495b00307b9a88ad49fbc024ad8019771a5d949e9c6722362e700642a005b073803215002d7b9c0190a8016a9ce00c85400b5ca00c85400b50e700642a005aec014e560018c577b7357aaab2da212c0126c001f800978009b8040006a6401000343d002951801a1e801000352d0037010001a970052a0c00f090084802578016e84006d402604978600783805f0006a54017600db04978600782805f0006a4c0182dfc016e7400400020e407610001a928010000faf00a54030049e0bc128031422c00027468839ac7cbf00092920052a00c013e3c0c9213600013638f7359397e001251c00a660180274486fb1552c26c000264400002896b818002897b9ac9cbf000928a0053300c01362000014cbd599da4a6038048e0c26c0002794cc03004c8f8c2fa),
  (0x336c1a262b2b2e16282a67848847414b8,0x1418cdc4e0f2e64f807007d18be01c01f46d977a2258568992b6b6c9255c7268e9956ff782bda99985e07847e6301409d1fbbe9209c03f77d2427ba3c0008a84c216573eed7a44c3dd1e00044c2000048437a4917828f253200013233950000991475dc3c70f991152a93ea328133d38319c1eef6d6597a6314ea5c4bff1a15086651),
  (0x39aa57f1a148aca2d6623f134af47a98b42b9,0x64e4e00c97400a6403004b8dd5e74912480e012a200004a8a12d5a82f00933e0046a09a5089800053389500c012628535690bc024ce801707656c129508cd09b0700a255342601c028944d20380488c1ee6a66b57dc01266c00babe9ce6e6460559f95532dd217cd4ca6403004a8e5b30313ad342380004942a000008ec16af0053b28005c1884b80324f00212d450960001230bdd2e0004720c804009286500004ae0b2e2b9a50960001210bdd2e00046e0b27270064960064020048c32800025506c45cc894c7ca7c0004b8cc39b29f80023506964a8d8f333a600002a97ca9c0004a8ce980000a919ebb5e324da7e54e00024c5cd953c00118833d76be6a2f4ca9149cb80e0154c8539a9338045e0d0ddaf5923533a600002b5d719b80593dcd2ed77cd7e9),
  (0x5c38186c71b140f43562a64a25558436233b9,0x90a735267008d2050b57005c110014ab002e08800a41509ee6c1e000937e005cf60004670200008ce054d090024df80114cd689ee970002328183dcd97c00126f400ae510010a30d462d24923dd2e0004630307b9b2f80024dd8015ca20020c7637e190ca94f2ed6576629a50c000f2339c7a20d529096ad4178049b500331769bb6845e453bd10598d62305e00a783000bd78029e0c0020001f52bc00b802002b669a092a0c00fe83d000031902d5e00a781000bb2a049786007ec11d85a164824bc3003f20dab09790521254030049c2e0c40064ca0059000c4c0be333ccf4f91642380004920800012482000089e05abc014ef20014a803004c89022b020c250c44a13c00024705ee9f000226819c00009a53300c013cce0000916065930cf107bd4531525301c0242184f000091417ba7c00089606700002753300c0134ce0000912076547eaa7ed32351),
  (0x5e189ef0015a60a62c18958bc561818cc0639,0x9884b80329d00295030043c284b56a0bc024f0801150ae8b28522490f008685c2b1bd4925490980e0134a9cf921331c02695490980e0136324a838021619ea7b0ab995490980e0132200002645884b803297002c400652e0059000c0a02375b85efd4d81addf9664800004d2c40065260059000c02022e78a415d2a004009d5ea5f810516f332b5ba23ac911799f3cec52e7830002b618ccb20600e6788007f85c6cc77746de611f1000fd0ab31ddd574f0461baaf768e5ca7ba4003e42f110cc27245d08fba4003dc219c345e8bd8a98c0001ea14af002e09800b82a0),
  (0x1704c4c233ea21871cb849f06c15eb7182a59,0x42bfdf8b95a6738a4bd0d0ce254d0d0ce266a0032b5002d800623015da06551901120350019598016c0031080d949ca69481000078e06604af002e2280080030f808a025ee9f9b72f08820000f14080004220a540c01088295e005c4300100061d01000080605f836caa84df944283dcd8fc00127c400bdcd83c00127c400b9ec00089901000044c808000401029500c0121088092264d0c374a0e2261ee97000225c06883dcd97c00127bc00a6403004b8ae510010f830ef5cd312be51201f624000026461160001322f74b800112a02000026c60f7365f00049ed0029900c012a2b9440043a0bc8add64abba8a3b3da284580004f28846939707009e648ab988ff087bbe2ea07b78c22c000269442349cb83804d32dcf6522f8fd538c225208611600013a8846939707009d840030880adcf6522f8b509ed19e008633903804060c1ee6cbe00093ca007c8c96a2fed011dafe89939380329f0029900c012b98f725c76ec660a0f44),
  (0x5e7fc5752e7b3513255c2b23204e172a8,0x2000025c611c00025c4a8874a53c0000a2508847000095188f3e852529c23e00014b089800052c22600014c800012630319c7a799a50000488c232c2002446abc260193bdd763b41534df0e00024993e1c000492555bb12ca550591150bdd306ca2a0c211b29000009b1c00001310d1673532336d40c2492a2d98ccc4760095200004ebe5b76d35d537853d2778f0d6cb2),
  (0x541f088301489e3643020c3e0983420c8880833a,0x2f22810fde8e8278e8d090b8900c7468489728100135085e7af6d927b9ac9cbf000946e0050001984060297e6a7fd2f7359397e00128d4008000052c22600014a000cbe0340a5f9a9ff4c2538e6fd0f95383dcd62e5fe0027464e3040fc2c071171d164af7d53c54619c57dec8b17b02d0c86a4a6b97005c790010000134bdcad69842e5ee6b24b9ff001289c00d1d98e4de80642339600a7f7000c658029fdc00309600a7f7000be58029fdc002e9600a7f7000b658029fdc002c9600a7f7000c1ee6a1726293ff804a250034da44a125f378b522421019c578ec8),
  (0xd4370fc2c0d4371744909c27144348b83f0c03aa,0x523b291ef06b92316adc4a2aa1119b5472caf703b319cb66f463489d76523de0ef256d4e20bb93222cfe0341130e59f7de2b55a8cf8000f3091e15202427c615202451fa7f16649f0001f4487b66522a29486d711fe3f9cd17802a06c00335e00a81b000c97802a06c00315e00a81b000c17802a06c002f5e00a81b000b97802a06c002d5e00a81b000b17802a06c00295e005c9900140a233bbeb8886294fa5857c3d458c61a03892471c9f1d9a1c5a8f811),
  (0xe92507036168641c0901cc7e2604c1462e14450a,0x1bb26e8c23540466bc0150a200192f00542880062bc0150a200182f0054288005ebc0150a20013164fa545494ffcd016c0ae0a714d2040001f9050f3acd8445444100007dc1281be41ea56f4a6213e0003ea0d811cd62b08ca7915113e0003e60800012909836d2cc0a250120b890000098872813649ffc5a03438c8a00060c804e0913c9d1d84e865f581b1f73593a7e00129b400835322ded221893765d1846ae09afe07db41d6281e51837d1cf5dda2768cd74e00b96e00325d3802e5b800c574e00b96e00305d3802e5b800bd74e00b96e002e5d3802e5b800b574e00b96e002c5d3802e5b800a174e00b96e0036be4bab512edd9d1232446ae09afe07db3cd62a0235704d7f03ed9e6b1),
  (0x111a2026484f2b2e225cb460353a2c308,0x274c136c3a8543b56f44dd79e9c49200001222f1d8ead65420000a56fae530984a67cdda1b4a93bb4d1557ef338e534244c00030e4022114fea7953240000264632c0001322000c3700800009f157f52cde29519600009e524a84dcefdd9ca8c8139407404435476c3afec23194245d663a49d894bf2b072),
  (0x124901acb31706b46203138800d0d90fcd10ec3da,0x82074000e140bdd7504e7b1a957b0043c2f6a55b0038302e9193685400004342e8001c0817170a2488000093173d8d4abd8021617b52ad801df05bcb5078c9000318c03844c95bcd589e58c20100000a2648ce21fd093447c06c5ee00cdc400b20e70066e20058853803371002d425c019b88010d5d1b9b23aa0c6b026bc01510a00192f00544280062bc01510a00182f0054428005ebc01510a00172f0054428005abc01510a00162f00544280052bc00ba0600280c9dc1657b114000c5b009950e9a3d9100031640325e00a881000a71596b5f4920b08fec4ace5ee6b274fc0025558017b9ac953f0009556006300282fa1e9171631924457147588ac4508b9ec6a547ec014b29c22e7b1a957fb0052b4c0d4ea3b821e318784286d6f908c55987dd24c7d2451),
  (0x70773720222d7a943a303c3f2c303a168,0x8d272f000057b022cc7777c4df118af00545880060bc01516200147aa1000321c02eca821d867342b1c60848b84fea67d3253100013a334000f30e3b5abb4faaa54c40004d8cd0003c420000144ecb636245172a771a6cba2bf08c29ad0d4e1794eaeb85a2352288a0c98be5b88da3318c1cd7cdba484b13b2171f2786d674c3c68c4675d40),
  (0x248b054292326d22b42b20456339c8e4a04f9,0x91e8001ff04bfc32095288a473c6cc92d516396540b5458e598c1d0003bd026476a20000242174000eec0b24e70067660055eb3212529e0000508914324e70067620045b94b8cca54c0000a669469c00014628ba420022a18e8b55fb86a654c0000a2753b59af6239953000029651a70000533a530849defcc33eabbeed26d98234d1ba731a4e5e0000a83019ae3c0174e40064b8f005d3900182e3c0174e40050b8f005d39001ae145f53280003ca094fd74524000f1823ae2fca732524000f08379ab5104d2),
  (0x301ecab02350944c291198cda6f26968521e9,0x8000202810006658043008f0800020181000664804000110409c0f10000e2500800012283c0c9ee6b253fc00258d8017b9ac8cff0009636005ed64f60011c300800023d0457aa7c030001522400007ae044b55d9da635c24d656d69eb2304063a7297898b97933e06000274680000f340813527ccc0004d8cd0003cb02eafc0753e66000264668001e481b721892674000e1a022555474b341f100105830181fd149149bfa0ee4da67864f34),
  (0x62b3b48c5230303a35494e573335a1c88,0x100002221200007584e1c0d924e83c7007486324a14e83fe3804f200008f1748cf00328c92853a0ff8e0134800009a40019ce019a6c82587ca98c92853a0ff8e013a00002745d4399033799d078e00e30b7f067dd9262db35c7134a356e98aa27e5a65c1df3d5d01180007313057e84000cd900b4bdc4b922741e3803b2dc30110649b000cd500ad6d61caa2a44756e5f9140e65600bc02365010000e5203180d40067c2005b000ccf00ae4fc3408000727011c00000f840b50019ef8016c003334033ea891b20),
  (0x3437391b554f4c9b3527313c3b153e698,0x259adfb8592dca1074b0d4aa3888c5e56a93c178c6b1a2e84c350018054006472569229010012228aed341232520200259bcdac437e940000492000cfd008000051080a5e3337a741f97663f3d846908ce98768cc88edc5aa5335244d5c5d8a0047113465290657bb531a6f504a00003bc2b2dea13a0f1c01da1000044c2b949be8),
  (0x9b969297a992394ce971933a95ae7,0x9808009913c7ae26f2cc000027440007320561f9a9e4a6c60001cb810f5c4d89912c51faad4c000c11802f7cdd2257a61892b2a77a359800071a056f97a4eaecd9f2547a031952bff6ca65fa97a1ad32a42a8a7145a4d40310a7006023001c30d9ce252cb9ead5f65122e1b72f69),
  (0x60d7fdd7ada2431869af2d14e5577,0xa215aacce548882e39abba17253400013cce5800027922b5564bba422800004d34206a67e83ee2989648b6e9e888d546611cde03bb84497ccf093ffa69cea2a34cf093ffa69cea35c1540db8400008cc1182e2000024104c241a800c08e0032a54ab806214e00c08a0038c184dba9a84000742065998ed893400200a54d73b41eacc85a7802ee980097e6b312),
  (0x1b19192626291a51514e81352d73d4d18,0x5445a5093569457877d25c86cd1928468b9bc668986ba21b32e2ba84c3600185d005c7668922940004020a6bb4e090c94a00021e1bcdac640e94000c2b802000014f603158ccdea52be4d98fcf6b720231029ce5a0c89cf6352a1ec013290085b789127493dcd64e5f8004ba500328c1ee6b173ff800a73014494e650e9be5ee6b272fc0025d18019460f7358b9ffc0053880d22539943a6f9),
  (0x6a44664b7b6d8f8d293f4b49384346298,0x148000822055270b511342538a8ce9ca6f92e8c40d5152580008d4f1d5ad1335bdeae3581c0d8006214015cc20000464220000089416c00310600cc51800080e048946080097195a652940004050319600009e6404004a8c74550d5180008060400004d328c1001262b6d3c025364a6eedb34a304004b3760ed29400043a0a6c35ce894a00021b06c94db266600061cc016b2a28c00042e0a6691fa518000854190d5bb24491fa7a019),
  (0x6a1e91684d72265333551e5d322919258,0x142580004933960002270645a6d0b6a0b133e1800088c18c2040111830200085a05c0a880001108380003aa808c425624a6020026974a46a0ed952780008e86602002765fa98c7bd30ff93ab325101004642d6feb45d25288c02bd39e0f3000022a10001d24042ba888805752000013cc22c000279102bb50640c2931c44b93fe326e661521692079f5312),
  (0x2ed94f5f35918ec0627d23194546293e8,0x25aff76772a9a4a7c0004aca6c0004ac253e000255f29f00012ba0d1c76544ef315184080221816ab0be489b02400139d0088459b9bb49354b16ad172f29460f7358b9ffc0051940289583265315c08d08e0001290c8000023b04e00001dbc05631423800049c2000049c200008e410000245044000076d0119422600014ce000009f168b45422600014480000513000009d113ce361692ef64c1fb8ea0000256188a4bd2930000129087fb8afec99d8bbc82a684b0000965d1014),
  (0x291a41428b731a212b294c4e52812e348,0x14dce4f9db330d6945200802445f75d9d29004012cd88dd7929260001c26014a980183d4004c64a8fcdb30e20285a7802f438008bb5aa888a607fe68850be5924a947bed83297ea1dcd94d08e00012108811b5f4509600012e28b5476e4942580004a8e5c718c59942230000ad8000028ea0169bb59cfe6a4e332beb70f991979a07af552),
  (0x51958a2334e9d122b35e314570a3d0a4de219,0x512000014230003216008000052bc02a786fd38a9d800642401543aa19532e6000080b804743fb82ba48d16cab8c8be67b9ac84bf00090590010000809804738edbb5a5cda325f0008bfc01458b5fd580af3000042280b8350018444005b000c7f8029788000210c040000928786a003087800b60018fd005d329000023b81000013a240000e2b00a54c00c21a0026309ab51d40800009b100000a640007148052a600610b0018cfffb49995eb88c2333a60002388195300011c40c6980008e206880008e205f4c00047103ec711b4f25cc00008de050b4f005e990012fcb8724eaf5c46699800070f8052a60061010013aeb690765d512),
  (0x73ab5342470135d31f3c2885226418a4be5c9,0x42230000ad800021c405087b9126293d7008ca4016c00325600a5d4d5d86f01b1ee4498a4f5c02327005b000c94802eda8b64c2230000ad800192700400002996014ab6a1812a4a85afb3088c0002b60000869017b9126293d7008c84016c00324600bb6a17930800086701725431959a1130000a67000021940587b9126293d7008c74016c00323e00adc608d42260001448000051200010c602000014233dc893149eb80463600b600191d005d4f0349850c000296900010c202ad0a498699a100010be03184080225406040010be032232984876347cb2b3274464849408c02f729926fd00231100612aeadf5937fbbb9954d2008025906404004843aa54b18000643401b1006a8c1fa),
  (0x804d4c64354044e744480d2f635295b48,0x42e9c017bc400727a986930adcd2c4d8c915e3d8ee951d69048a80af1ec774a8eb482467b1a9576007f17d40c71e8e425b75031c7a3912e6882a39f7bc989209a9b06e34e8f5454e100bdca651bf4008cec017b93462bac0119d8020f34030c9ce3915c6359ef808a62144b8a65b3574abdb815b1c6b817b008a009b820000879015e00000208601b84000391e00cc0d8198031422c00026104209004012640c8080094414eca11600013f0800009f87890040125c0c8080093c1d7aa),
  (0x130b83a1f0f0dd098e158cd06be5b2a9b42e9,0x2131fdf4b24395bfa8cea6104e4a1125275a25ba4eb480a00c308677254a307b9ac5d3fe00280300579cf2d0433b3a38030b7800b654700616f0016c68e00c2de002d851c0185bc005afa38030b7800b5d4700616f001a0080239885641a2cd317c390d3292a1a5cdf82733e180008984c1a84b8030b4800a6d3b427c70001110c58d4abb003fc2c6a63b003a1402faf666c489f1c000478c58d4abb003f42c6a63b003a0c035eccd892f5006214e00c2c6002d425c01858c004838468b4b283dd39458d4a9fec015b24a307b9ac5d3fe0029e6015e8b822729a753b64ba4af9),
  (0x6e2b232b2e151f26a5822a4e972a32638,0x85e006214e00c33a00386225504a5973dcc72ccccc19f899631a7faf64752cec59294d21d425cb56f4420b56ade935cf700618d0010f80188538030c6800a176197929460f7358ba7fc00503a00af39c96c066c147255ab2800002899095e9f79aa6e51a4e0f6b12afdf005725002b65ed40c035cc5a0a4d68a51e8423a31b9cca625cd3b0046d60088e4e524),
  (0x310989d07301acd6ab41164fe2e48a006a269,0x20000448ba2fe000448cb34b495608db44a9197000229b2512b199d945c0186dc005b08b8030db800b5f170061b70017c700011b1010044f036ba0d10c1d035cf70061b50018eca14600011083101004760b6d967a28c00023e1308808023906d967a4d73dc0186bc00482006214e00c35e0038c1866ef928d410000445020003b2c032cb9ea17067a0a0010052c2c5c1921ed300002208142d3c017cf4004e139cfec96a5995ed92980001168200008f410001d860158c2739a194560800023b060001d820112ccaf69b48839dd37b97046558c0b324),
  (0x3c3c43584ca4d47bbd704fc86026506f8,0x5249a348ca8562245788aa9287b93123c147cc16827e15180003c780b820077a806e09f0c0004420841681309f0600024a1507c700011f0c404011ac0e8274aa89f060002461000024617c700011d0d1101004690200004ac3a5549f26000242142272804013633d14ff5f3600025c653c0000a594f000029998020099193db4ebc99f26000254672804013ce86ba01294f00002947a4a6d963348cb8001130ce32e00044c2f93000122339402009dd0d55425000022e810001dc60155d1e92abb05dc95232e000468d9258ac6ccf8e00022c6202008ae048d66968),
  (0x1e916120594f1e8272192c4fa44d543a8,0x131c4735400001422000cf480200001446802897422b73ce0080000511600ba9b67932a87ed930b4f005f89001306f6639980019e10050a00667d3428e4504c9530030f7800b50970061ef001467cb59db0040000287f006652c8058bb4c6d0ea2a16b1f94c92c000013625ad401b7294000014480033a6008000050ee00c8a60fc864e7cd0ea00a8376318af2c46000673c0159650f8603c89e33a54a2fc511),
  (0x448b646838543324864936441e1740138,0x42c85db68238d48717360ca7c002203801933cdf5d794d60de71a10001f4405b0a00080605fb09a0840007cf016c280020081d88000092c1706dc8000092411000001350aeeae80363019ab4a33a3d3b2a600620d0016a12e00c41a0026b4bac4c0000144e80335475b689b0055796a899d3000015b24d1c1d35d7682666765527800049c3aaaf6d5cd4),
  (0xe3b50abbe855b05da1dbae890a197,0x13e6a0002699802009b11f7a52c92f9a80009d9802009917953b96accee1f7c9233bb0bb3596520e00c46a002ec98fcafe995c3d59244d4876c8329eefd4979329796c495bbee66000180c8016af0055a08005e29400012228d48a528000259d182b5420003ee80c08002078134b6a3d12e4a8f3fb3393514dd7f4),
  (0x21772e4c33ed5e4c4d2e22642b33bfa28,0xa5c8111249200802446404004ac27b7e288c326fbb39bde8a690040124ddb25d725491b18e0cef75ccc3d8d4abb003c2c0200038e200a54c00c4a6002d425c01894c0051f47a2000607e0062e008aaac8324a500004b33d56be7f32a50000492d75d5d39d4ac66d8d8f0f357a78b244000c0d400c340125041032b24efefc259d233b556b1703f33e3400049c2e000008a416a003120800b60018178018eca27c540004f394000302d002d5e00ab55000bd7d74),
  (0x29c4dc929559e4d4ab629c5869e1e099302e9,0x7c680009084cb19e3d159a4c6a55d801e66017c540004c8e10000393200a54c00c4f6002d425c0189ec0052ba93e6a0002799b1a957600798806136000134b1a99ec00e4b8030efd17549426c6a55fb00498be6a0002699b1a95760079780613600013ac6a67b00392a00bdc8734994e0c6a55f6008ba0651831a957d8022e81b11436493a507b1a957ec012c800012cb660349d283d8d4abf6009252e067104ba507b1a957ec012b2a418d4abec0115c0b8d02742cc00008aa04000205c05a0b06a003136800b600182d8018eca2e210001e46018100040a809abb29000009d1840007908060400102602c9c1c0189a40056232ea00002470400182a80100000a3e401449d8b4449ed880211a19edd994685888666b9ee00c4c200285a7802ffa8008b26c9fa7a55d8b1b02179),
  (0x7949d50f4391e88eed23e1c3a5a2ba149c2b9,0x4f8d00012883100000221404000211c05d01a800c53a002d80061160053313e3400049e0800012782000088301000084501000024d81081a800c536002d8006112005327c4a000299c000024c81000610e00656001049dc2be2500014480000512000049703000308500200001494802000014e273cf37e8500014b4080024a81345268e098000092607000184080192800e11c6a0001ddd0042934d84f3271e800447b002e64a3d00088f60060e6b1f1fc002474c0043feca4c660001dd90043ec058973274e8004477002e64a9d00088ee005cd8329f00088ee0060e6b1f4fc002473c0060f7353462bf60091cf0010de2a8199b141ffd5400200a26ca007fa4d1993400200a5b1803c8262f8667c4a000289442d3c01602e0012f9de325f428000a5867adc7ecccf5627682b2),
  (0x4c8984826811584289680ac75e5639b1ce9c9,0x5100002968400014cb298003809002ed2858b2675706c092b2a27f7599d5c075a4b1b0a4f7007085f498e00e10b1aea4f7007085cd9b23f0008942005efc8dd812992a6b0360091f7001062a216022649211183dcd62e4ff0014a0802e94f7e6632a500000a65d078e000533183dcd62e4ff00149f80348a7bf3319a742fa587a4ed664fa018ea88e361496e00eac6c272dc01d58d8465b803ab1b07cb700756360e96e00eaf7494cea004493002f7498a6fd0022498016360896e00eb27666358d580d28a618000018a940058853803152800a558016072001729202404b600e0801cc1005badd5952d2040001eb20196018800c5420020003bda00b20018478019b9619415422083800000f5700b820072f401ba7a542b800a510),
  (0x2b25d361e911598a51148844c29130a496559,0x8842d3c0160e200160daaa536000056c8c6e000e09c0080001248225adefd220002899460f7358ba7fc0052d600cfcb43d731b722728f70062d500164dee00c5aa002c93dc018b54005907b80316a800b1cf70062d50016deaa53c0000a2508e1c5fdaea53c0000a500000a500000a6400002945d014000a51a17f6bb30e80a0005189785d0921c8a2a978cc5e02244a514528b5997041dc714d06ef82a24311f303bd990b4f00582a8004b9a9210c6e000e02c0087a97a),
  (0x80ede54a9292fde87f36894f25a2913518b19,0xa0f7362962bf60092410017ba0962bac0113a400a58a0b0044e90038f00202854a89560300515032a3a0f4ab718028a817ba8962bac01139c00c1ee6d12c57ec01247e003400400a59460f7358ba7fc00531a009fcaced98d8215b8039502c6b90adc01ca8163700072a052a030045c284a9ac587e01247a0024291ea536000056cc4a28adc01c981000b08b0008a07cd9394c001c881457cb4b32cce80a0005128c6a55b0038f0200008884002c21c002a026ae825428c014a950030052b1b80038d0295018023c52ac00b085000a4cd08d98dc001c58144ab002c20c003024da758d4ab60071204000029450778499009f538950400029594c001c2818697e3862ba66392ad801c181057e7f732c86000e0409a7b847c6a642d3c0160ee001480a131b8003ba0bc095600583a8005ea04c44917831b8003b608000126829560058398005442e9e65a4),
  (0x6bbeccaf4658e8dacddedae3af3534f57ee59,0x1907380318e800b1ee700631d00170800ee40b880075d48b13c748263700076e058d4ab60076e05a800c636002c6e000e19c00b600188480136c04c400631900164003107003702637000766058d4ab60076605a800c62e002c6e000e18c00b6001882801b824a80c01198330257801615200100062060058bc01585600198498818023104df126206008bc192e3c01614a0017ca53c0000a6718dc001c2d8014a80180286130000601a800740351000028c654c0000a317b9ac8d3f000925100173214e80044f9002e6bd94f80044f9002f653200113e40080000533e00a5400600ad8309628900700a71636084ee00e9c0b1ae42770074e058d4ab60074e040001148307b9a8a258b57fe01249e00224a5ed8f7359197e001249a002e6425d00089ea005ec96400227a801cd8012a00600a11204eaa90000144ce6525d00089e6005ee6b292fc002492c0053400600a65de5a1ed20000295cca4ba00113c400a6800c0144fb19f79348cc0e01108328cc0e011082c6c233dc01cf81635d19ee00e7c0bdcd64e5f8004923800f70af91298d8213b8039d02c6b909dc01ce816352ad801ce810c00358dc001cd81629144ee00e6c0c1ee6a24a62d3ff804921800c84fb60c9),
  (0x8a4d595b461f5a43a426306d1a2626338,0x131a956c00e320200161a200158c361fcd9400038b809966934d8a6000b0cd0008986953718732bc00b0cb000996691963a6635fa0038880c7350b8547351422e7b1bf8004a8aaefcfa40000498a486c8992845cf637f00091194e1173d8dff000a591a2e4b19a61a9c96ca5cb6dcf256a60b9700585d8006568e03a538c23488e744fb8623a495c77c1f1926e333f9c0939),
  (0x4849cd2802f8a89e2b19a88321935120b2339,0xc6a55b0039c80a54c00c6ba00222ca014e299d30000150e400c973e00b0ef000c573e00b0ef000c173e00b0ef000cc01004f36b0e4ba650000225040007350135757b632a20002230594c001ccc05166746899299842d3c0161d200117c066492099bdcdd950400029556570a9072985370d85da49738360b0d9e7a701c01c9c05d280e00e4e02e8600041e0c7bfb495a1d45b8a4d2eb801c850e00e42024186ce812800071f014e7ab58598002c354002b3170dbc454a245a4085c3b9),
  (0x170f0ae7843ae4626169978928032200fb299,0x50301d0daad33840075701b95410a031afd001d5406159542780000110c0b1afd001d4c06d819a24af002c424002000c58c008818265819a4c257801620e00100062c200400004f880000988516066a7c640a422013362e42870074b010fde2dd19c6a55b003a480a543003a480800005130005880800601fbc5afb38d4ab600747011386b59cb4cc9e000e3c09a15f3eb2780038d0345cf802c3ec003170e6f27ee004af002c3e4002e1f5ec92e12bc00b0f70008003151002e1f5e492c00001370b90a1c01cf4048087d79258d4ab60073b014a860073b0100001363254c00c6be00285a5ac507e01254600300e5944299),
  (0x2a95f8415026c5426cbe414931d8ad174e41dc2ba,0x4c8a5400600ad4a800c0154a5580162620014b9e2bb14241c020105cf6352af60080414a8180201058d4ab600777014a8600777014a803004f2001625e00133abb60f7368962bf60092dd00183dcd9a58afd8024b74005f04a8618029cc06327c12a78600a7301849d17b1a953fb0053980b9ec6f80043d0200010f40800009e613ab3628503804342e7b1be0010d080004342c6e000ee6020003b980800009d4254d62c3f0092db001345d57265400c01468295e00589480040018c18014882a4a00257801624e00167aa495006009f1e12bc00b125000800317f002ced49000004e8a54c00c71e002421696b141f804969800a89daa5400c014a95006009b1000638d0014a8018029942d4d6243f0092d10014a9a61b254018026450b535890fc024b3c00529481ea794a98018e240040000294d0cdec9a2848380428800009a50b4b58a0fc024b2c00406d9d629144ee00ec203013c45c26635ee8ee00ebe02e7b1be00109c080004270285a7802c45c002081bd242d4d6243f0092c500189ac2d739942674ea31a9),
  (0x5c52938f75d2799a5dc577d3c9e7ba5611879,0x520000100c0a540c0100c0b840070c8040002084054ed452800024e184b00009385cf637c002008173d8d4abd8020081635fa00385c02e7b1be00103e02bb30692257801629a001000634e0044b00312905068254a950030052a578016296001000634a0040000282480100000a26890506826934ab0180286814af002c524002000c68c00c976289e3292a00600a6712bc00b14700080031a1002e1ee6a335000056c2728b9ec6bfc002b64d0018028923c0087a4e08133400600a523400f20993559a33a0000a2613945cf637fc00289473d8df00084c1000084c16370007048040007048050b535890fc024bc40060a0a0da4a33a0000a584e5173d8dff000a500000a594e1173d8dff000a573d8df0008441000084416370007038040007038050b535890fc024bbc0068a0a0da4ce7b1be001078200010782000381402aec727a652ae8b1be0010682e7b1b1f40083417341ecae54ce7b1be0010582e7b1a957b004160b1afd001c020173d8df00080901b5f168b84af002c4dc002000c64400881826601fd124000027452a00c013a295e00589a80040018c7801000013e2000026214abb51d594e7b1a957b0040a0a540c010282c6a55b003bd80a543003bd80a54018026c52a600639f0014c000b133000a8a76b32c0e9),
  (0x612ad3e7c4da88d070fd320823f56b50bafb9,0x9d014000a51a18dc001c72010001c72010cedc5d04f397a8a4c6363a0038dc0316e000e70c9a8b065415d3527b8e35fa0038d402f6e000e50984041cd3a43128c9198d7e800e3300958da6a82e08eebd919d414000a2594c001c6201458856b242251b4a38d8e800e2f00c5b8003b8bd3b6d3ad12e054b6c8d08001d45c9ba073b80a95457145b800398bdbcf4ad47f966028c8cc6c509dc01c5201821238038a402c6bd09dc01c5201721238038a402c6a55b0038a402950c00e2900a169e00b161000a1696b141f8049888008e6937b64b912169e00b15f000a5780162be0010006372004bd1c32bc19089232f6b9163578062a62f6b91635780631080254300388402c40063c5001640031b30035da8098dc001c3e016352ad801c3e016a0031e1800b60018d8801aed408701c20038740294026bb504e7b1be0010140b9ec6a55ec010140b1afd001c360173d8df00082301863b50),
  (0x490a984ad29a218b0c5393c9b5040886637c9,0x148040092592c001d8c06404004a8c3d24d891a249a6913331b8003af808000ebe0295e0058c680040018f38016110544000c7ee00285ab802c62c0029560058c58004f477d264b00075b0133bc24e4964b00075901a2e5c01630e00179261a4acc97802b41c002c6e000eae020003ab80a57801630a00167aa27458df00085301743000214c05cf637c00214c04000214c052a01802430460076a2212a00c01362c257801630200100063b60056299a49980600991977a2d81293300c013cd1de8b604c527280e0134b1b19cb7007218061390e00e4300b1af9cb700721805d390e00e4300800009d66420a1eccd72e00b179000a6403004a43acd2c092141fd4493e25000144ba307b1a7e00144a31b80038f40200038f40285a9ac487e01264a002e147bae7b2f89400052ba307b1a7e0014a000014b08b9ec69f80052b1b80038ec0200038ec0285a9ac487e01264600340a3dd73d9),
  (0x3a1e0302a4215d72a9a748690cda09d983fa9,0x14ab4eb190f16615f501401c83a784810257495bd37939490087aa6ad4430e60016968004c0049560058d480046a4000005695800460050080104c0009c8002560080018ff80100064110014a98019044004001826e0015804581d40358031001903c0055b0019000c7f400a6e020001c481637000773016370007348058d4ab600734805a800c81a002c6e000e56400b60018fd80136c0800070e04000771010001cce014a86007338058800c8160020003957002c80063f200570400038502c6e000ede02c6e000e6500b1a956c00e6500b500190240058dc001caa8016c0031f7002b84c6e000eda020003b680f095e0058cd80040018fa80170904a6263700076b010001dac0400009514a806009514af002c664002000c7cc008000125080001270a522948040093164b000769014c9c40fbd4c040091164f0007670194f000029653c0000a26536cf6b27dcd64a9f80049a1800bdcd64a7f80049a1800b1b800394b002000394b0020000484307b9b2533f400934300183dcd9258afd8024d0c004001824a001069aba),
  (0x151f223a797299373f2c303c413e31308,0x233a811fb7ce8278d57090a87059a1e249b22000024c5ae180024a15a785cd01349000012228000048c270b7f8a71794b329b5d8c0014ad70c001210996d27908ffc46337c2cee4e3111dbc190a3751aa318ca8ab9c7488e5232d46ce49026f859dcab0228edab420dcd97498b8f495be6fd5fea30d4a8ab8db488e8d1d776ce4),
  (0x4c3769b9b96e9c4b3f494d4d500f130d8,0x957a920ddee0d4120918bec34917402213e0c0004a8d02165362a6071889f2600024c5523a7a018a192003142ab2a81e167d874a24f930001222a91d3d00c30c9001861b6a343c508f8a638a000025948288d8dc4e297d59c91f83000124be018000ad7a8c620957d4d55947b1518c412af04f7e64d632810db0793848a226a6cc5e1dfcfb6a38936524ec1454bf86cf229460a2e71f67ae919d8d112da9620d81caf0858ce0087601580),
  (0x158b8589d502d16e9a85b19a0cd29343965c9,0x23cb35d7219285fc77342535c03924f40129674f4032a0a9671a48647ec32a0b1bde1c90094b38d24323f619304643205619304538935148094e38d24323f619105c32190ab0c882aaea9e94b7c44094e38d24323f618f05c32190ab0c78365b9d5986c5d4412800031a08c8640ac31a0989d986adb675bc8851100044c2c88c00226152ce9e8062c152ce3490c8fd862c12e3422990104a0dd889f0300013ce29674f4031208003120856b171cdd504bf7bd127ccc0004d2a99d3d00c383340061c1566912caf9266df4f67f8be66000275533a7a0185066800c2834c1a44b2be499b7d3d9fe3274c6923e79703aaebe24d921000512c945aa59d2c7d0144a3140f284261dedfa9dc942141b373e432191bc2b14b064a6e7c5aa59c692191fffb14b09b9e32191382b14b08ca6e7b1aa59c692191fffb14a7aee409c0021e3a4b0f84461956afa1a36fe1f69e4dd0c2),
  (0xcddd7e25cadd1a4cad5ae2864d217,0x12000012e3020008485c364dc952c2380004a8c480020e171a2e5419b0ef0d5a826529c23e000144d4976958ea54cc653c239df33e11de3754956cc15edb85b119d983a21bc3ba524a730d59d8653bb4ac6a8a5e44142282f9beca087bb284ed4ad11c3c2e24),
  (0x5475703a27302e212b2b331b296d5c828,0x11128d00012e3278783a4946580002799100012a31986ad2832800004d328d0001262eed2b1c8293db306097ec70466feabb5324a7c23387ca952384670f95351ca4448953e2ee00c92e1020311492b02c49d34bccbfc7408205eff1d0400010f0ada50010f0bcff64864230810004343172a41accd2284700009086240010b0c2708758e5de4),
  (0x60b8aa04caa7ab74855b05c50ca27,0x9c39ce91c8d2743aafef05e6482a1502be8d13e597a6124831ceeab65408000a54da60d5989a61cd51d7c293350f283baada2310e3bc48a03b3eaaac93dea9817f9a531742ec44b4d65504fd954210769ce8),
  (0x671c2a4fa0a156693a613c3a353b3c488,0x18d52ce97d00f5c0d02abbdc4665414d02b816e829a0800021507c064dd63b214410011d0c50002130624001e7811d7e241ffe914410011b0c50002110624001e681e29f8907ffa488000083c15a97461267ca9980001170a3c4e2d10d9416221e1d549eb36918d2800022610f0eaa4f59accc67bacb0ea88ed88a8d5961d511db119f575a83d4cf2596cd241d362a229465cc4ea1683317c79a0059e89d7a371),
  (0xb215973c4494d6d481a4968682e606a8,0x258420f92ca2000025c5f0600025c64b2923e0300014491240002546722a06a53c0000a594df0d8000a594f00002999a00012632b6d3b0269a0001222fb0d936254b2400025992adae499a5000049327c38000926435f9c94d0000957c929b7a6cd2d6ad12daa001fc4868b5ab480003e8ada0a00279597a0e71296d5000f620000269109d3b21953a59c28c1a66354b3a5f403db0223b524926354b3a5f403d902f155dee232),
  (0x247ebd6f486038694d382226265a2e2e8,0x72c2ed619980000f040a96c69d2fa01e08179415200001322f8180009910000ff82a5b1a74be807fc13081753200013cd32000fe8294b5380a2664000269ac27e1f16696c99d2fa01f906c27ddce660000fb82628bd2820007d41810007d414fb8532532000f9823919e61b1980003c280868509449a29227d8934524ae34a548ca890007fa051f2ed5efdd2998cc52ec8ae663310504979),
  (0x900e2c7b2477809adb442924262940258,0x31aa59d3f403ad090533b13726847917090861809f019805ac080003dd02b6a8007ba040003d880ac12c1902de10000229056d14004520800023705e2000046a0ada0a0026e10000f5602e03245cc14004d43320004660cc8003d480f0fd6aaa57c060002957305001330cc8001188332000f4e02000014a34d6ab2e60a002621d1293523f5c9cb09b2c2feb19b4aee17865608c0479d32e60a00279d014353f5c8b609),
  (0x948a44c293aa74321e1088ce2524c1444c259,0x1cf190c8c158828400020a100000a2662d4d38d24323fd870c162d4d3a7e8070c150a175a1914bb986994c2ec58c764277a93d56998b538e9fa01d61539400758677504c5a9e71a48647fb0e90a9e32190aac3a431dd421c77511eefd7a521b22e4a72c412e4cc5a9c74fd00ee2a72800ee33428253c6432155875154685098b534e3490c8ff61cc58b534e9fa01cc5b42894f190c85561c45ebcfa47704fef2551c13fbc9),
  (0x2a3f298b06e22d18b88da1e80d29fd12bf109,0x14c3adac4efec8a1aef3a3316a69d3f4038102a62800e040b1aa59d3f4038102000381023388f89a34441316a69c692191fec3be0a9832190aac3be0b1aa59c692191fec3be08c86402b0ef8237094a197198a21316a81d3f403ba0aa0a003ba0c63bdf451b45f712911316a89c692191fec3b60aa232190aac3b60c2d63a86d0346693d58931ca59d3f40392c510885c9b76e1ed8568b1ea69d3f403aa8d5d3deebd74817093abc662d4d3a7e80754153140075416354b3a7e807541a8060262d4d38d24323fd874c15306432155874c16354b38d24323fd874c1190c80561d304604e030316a71d3f403a20a9ca003a20ae60800020a173c6432305620105cf5b464323a56201058b53ce3490c8ff61cf054f190c85561cf0557080002061000087856d280087858b538e9fa01cd054e5001cd066200008085cf190c8c1588685cf5b464323a5621a162d4f38d24323fd872c153c6432155872c194ea4e7ada32191d2b10b0ada50010b0a980280144a31aa59c692191fec3920b1aa59d3f403920b4c3dcd73c643230562121000084856a6b00f002956d02800a562d4d38d24323fd871c162d4d3a7e8071c159d2704099cf190c8c158838400020e1c62d4d38d24323fd8714162d4d3a7e8071415a8283712),
  (0x44ad9276b341a554aa170844c545d3084e309,0x262d4d3a7e80746054c5001d18117f69849316a69c692191fec3a102a60c8642ab0e84088fb837594a60c8642ab0e7c0a98a0039f0310f048afd9851d252d8d3a7fe809584dd252d8d3a7fe8095849d152d8d3a7fe80955306432155873a054c5001ce8125ad67130c86402b0e6c08000e6c0a75511124000478c9000714176d0234800004f2e8140009e6480008d192000e183a233bc4ba014000ad98d52ce9fa01ca810001ca8112547729963bb5a16e0a6d885d8494c78092d941ca0010a237652b8c7b4c000106200039c2a60c8642ab0e2c0a98a0038b02e4e6a100004088000e50a9832190aac38902a62800e240a8c01c244dcf0bf96487b546974ed2),
  (0x8be5dbe45871d796ba6b29498de1646b8,0x190c80561c0c045c64f1b10393932c7fc0866354b3a7e8071a058d52ce3490c8ff61c04058d52ce9fa01c04058f0131aa59d3f4038b02c5a9a71a48647fb0efc0b16a69d3f403bf037026354b3a7e8071207a06354b38d24323fd877a058d52ce9fa01de817828818f534e9fa01c38165c2f0000045e0b1ea69d3f4038503713a0500026c400011682c0000e0c08c86402b0edc08000edc0aa85249a00022b05d32800132334001c081778095aa57405000296680008a4174ca0004f334001df068f012b674ca0004d334001dd07c2761c927cab2fe366620e500083417b98e92316a69d3f403ab02a62800eac088075e92c864000ac52b16a69c692191fec3a902a60c8642ab0ea4086ce119acca60c8642ab0e9c08b7314b995506432155874a05964a1275529),
  (0x11c441e89724ce28882109021374210a4210dc8ba,0x7ce40004c8bd4ed989f9c80009e754eaac9f9480009a56a6cbc0077860d539f127e720002766a66800ed0cd8a003a903aa6f804ca62800eb0b1aa59d3f403a7020003ac29d54908a0419252ce9fa01d281190c800158a2856a6cbc00748541da11cea96537c16dda800a66537c16dda800a7194df05b76a0028c65373e115b7fa0029964d4d3a7e8074606537c16d190c8da958a185535001ce194df05b76a00286153db42a49b44a03c9692a57f6cd9f9cb44a537c16dda800a66537c16dda800a564d4d3a7e80736055a49e9233357e6d8921e927a33acd5f9a124b83808927a1eaccc929674fd00e440ad4d97800e4d7e2bb92),
  (0x80311bd403e53b55201655dd329372dd394489ea,0xa9400e008001946015805f00b00321900ac39f80bf00b58098d52ce9fa01c24056a6b3c0077415b680077416354b38d24323fd873d016354b3a7e8073d0173c094c5001db056a6b3c0076c10001c1c054c190c85561cec054c5001cec05f304c298a003b20b1aa59d3f40382808000ec82c5a9a71a48647fb0e7202c5a9a74fd00e7202e58550a30532a801122f8c16a6b3f8011220003ae08000e0602b6d000eb82321900ac39b808000e6e0250d0a048a5182d4d67f002398adaa8008e5d182d4d67f002396354b3a7e80701015a9acf001d5056da001d5058d52ce3490c8ff61cd4058d52ce9fa01cd4049c90f80c52538adba8008a6300008a5f15b7500114a98a003a60ad4d67800e9820003bf02a60c8642ab0e6602a62800e66025612e7fe2bca900008d9414caa00468000235d0532a8011aa62800e882c6a9674fd00ef408000e882c5a9a71a48647fb0e6202c5a9a74fd00e620312a60d7343c730000e7820003bb02b6d000e782321900ac397808000e5e02584c6a9674fd00ee40ad4d67800e682b6d000e682c6a9671a48647fb0e5a02c6a9674fd00e5a02589f29000131088298a003960ad4d67800e5820003b702593a517b1aa59d3bfa027c63273d8d52ce9dfd013e2a62800e482c6a9674fd00ed408000e48256ea9f224000548a610f9c80009d19a99a0038e08c864000562ac66c5001d98161cf433b7e448000ae71f390001363362800ec40bdccd589),
  (0x4ab8f4687515305c652ab56b94337,0x5156d47725eeed66ea5e9b8703ea26b8600095169d67b4900000931100d2a254ad70c0012222140d12331eb714385954776337b634bc60eaaa92f3075e68a05bd98125376e25493285d8cdbb152b206b09d25cc9715c240047756e7ace400),
  (0xcee9bbc90d5bbc8b0c6101640c197,0x8c8c00015b28ee183574725aa29aa3b5ddf4ed18c69086999edc4482fbf63e5368a626f49c57ec2f1d002718f7c10fcde5e456ac144fc1f444a3ddf37aa687462a5aae0bb40fe2bea8e8278f9e56d7ad5719c08fe09e130310e50a948c0fa),
  (0x141e192853212426242020202a549c3c8,0x420a84dea2cd13a8b34908835459aa594f000029984b5c4e133888011272544fb9999165b2049ca5bfec66180b05021cc746825563a34230b1b4a048980000fb0b4c47356f2a4800004c8b5c180026440003e426c31ed30a6e22835920e5452c831),
  (0x47ad0a44290ca54850f197f910ae7,0x48415383ad70300052b5c0c0014c9a8fe31313f1b11230d39985989f57d490869b1e8cc54d86a59a8fda9260ff86833704a137b55b44ed56d240000448b42d56d52b5c0c0014a00008e6816ab6c11c51e49b6712693a69),
  (0x622e2a3219252b2b2e2f505047a96c428,0x4a6d76300051351dd8cdee8d2f183aaaa8bcd67c9ef48a4bf1827af6e1cc1db9a2816f6a0494ddb89564ca176336f054ac81ac275973040f0063e7428c00023e11ca2b4703228c00023a190eedee329242141675bf55f30396b8180029400002996b8180028615a9722eeddbe84646b8180028215aaee1f33d7508a94bc3f0b4ee7b131),
  (0x5d4549986a55a93285720910ea2e7,0x1b2ed693eb69d7060009a67092a3c2ec8bb5a3e4fa6bb64e9000012e2822393e48f5e278af332463b2b4ec8d3070042d35d34b48446aa0943496265555318383f5135c30004842d3adf692000012e2201a944a95ae180025444281a4466c3d6e2880b2),
  (0x8e262e412f572b33442b352e1c2c8a9c8,0x52b5c0c0014a00004a420000279a0747c7930a0cf95d90d4ec09a72d3000012308c2fe42491b2af005f654ad70300052d22af005f669a2714e8690d65e935326798000091140c2fc4248eeaf003f6524c2d9fa912a9a45fd14b84a6f0282a2a1c1b7477d200001362d7060009b100001350d88d2692845ae1b00056c00008d41000025214125478e59),
  (0x983840110b9a4806e8b8c85c341c904ee699,0x123c02780978059c09170558170a11c0002421107800003d4809c509600012e28d46a509600012a339600023281d18275183e7497e0002b6307d272fc00056ce580008c606111800056c00008c6070816d4792644672547755988bb5a1c3fa643044951d94664105024a8eba333e180008b20641289f0c0004570200008ae058501bfb692000012b08000099168747c792),
  (0x5eccdb2bb675418b0d3a14cd9b1d7,0x49f800482b528ecc0c26f95731672f42e20e8b2616c89f060002545f391860153f2480000498ba86e9a752688a95f060002445be96418117ec31871da2079ec89a3154b8687638e98c2946bcb8c4040886dbb8c7917e8c48a45fa3124ef9803c654a2d6fb5e773cc5db71ce4fa2232f1da00),
  (0x212b2b2e181e5581212b2e19252b29678,0xae2283924d78f0233328594ae42c522ed379afa1cc38fd454499fa924e1173fe0004d8a89d3aa4000052ca9800014a000026466a95d6ca1cab44a688fd5c3ecb8db709523d3396db4b1431b8894f71a29bed97650c654f4ca708b9efc000aa67583f55332),
  (0x124420eca12098584b258cc2a2a1b9d0f63a9,0x38d18b50cd07ba538b1bfe00142307ba728b1bfe001422f831a36001422c681800508a3444e9d41ee94e3f80014cc1ee9ca3f80014cbe0300014c80000532c68180052b0d3ae849a0f74a71fc000a260f74e51fc000a25f018000a25066157f048428b8f2666385e3112a551a271ed99f0c000472f70b7fd253e180008a5c6898166596ecb118411cd1cd4230317dee4888658874343949000009e58d060013cdddee3a5d8e58d0180056c00004a88b3219f1372044466135f7165031),
  (0x595a540f13120c4c3a34bc817e2249218,0xb53c143f0ca8ffda76882142e7cd6f7a5b65d51fa8042db088703932414239cfa31c0219c043b815c13e1800089c1381700e13e3800089411ec4f8e000223076507ba538fe00053307ba728fe000532f80c0005339c1bc541ee9523f800144be83000144ccf3d0360f74a91fc000a57d06000297d515149925228f6a9653c0000a5a48a3db4872c792),
  (0x7a95186636a7b30dfa55a8b16,0x50b02b74fb2a70a0d99a8a89f9454845b7d33cedc2c986929421c8693a244a12dcab3d24ef43fcf5ef9469bdcc7d92311103b0998e6a48c6715410da2a8421a4d4913f3c8e7de3a4),
  (0x58d59ac62c1e3f36ccbad9c611937,0x2452a8a61e921aae4fc3884e544ae4fc3884e66a5060d85227e29418361496daf4a4d6ce526d98adc5eab822d871003f44f09d464810f056000010382f08410f11000004b8bc800004f200008a845c2a3339f53a767184c5594),
  (0x3533152b835757294e4e2e2f532b2e1a8,0x12edb8ea5567f2a55b8ea5567f334550a40207b455100001270be0c00049c200004bc2f5c4d27c0600028448a13f2e3094fa0c00053292effb66699f818094ad4fd06000297cf325e155339f80010f0ab33018592157011d9c53240d995eeecbe0300014af55c04549d4c7280c24e5292adfa9beea67147e8),
  (0x212b2e1a26262e15272d57568935332c8,0x11b8e9024a36ae5f0b64837edf9f8f4ce217d13f5c745925b1d4dea643b76b575754c129426d83d9724545822d9c5927c06000299c3c26103e697c0300015b0a6954817df3d478e00052b9f80010c826482991fa6d119075bef30aa7950b5bef30aa798c3ab3784a4),
  (0x56a499b8664f1f431d5ca92a532e7,0x265b40a6a5952ad029a9666a2a48fea2aa57c060002968ea2b78881a5726c826081c2284e08708a2e000009285dd0e91248425d0e912a0400052c7bfaafe066000045c281dcdd4b64a4612d5c6983b9ba2cc8f663ff403a9),
  (0x953e3f25f817524342429075524547198,0x4000026c5f030001362000026210000132827be018000ae722cb59d3000015b0a0adb4054d7989a39e70002766e79c0009d939fc00089c18b9fc00089c173f000202405508bdb1c2a9000009a4000110c0885550200110408fccb4d9f0300013e3c256527c06000284482aca91f418000a660e9ca34fa00054780c74edad9d060004c8be83000144f95e1b6acca14e00045c3e4c3fa2b33a6f3800134934c9af8180009d41ad8b11306d374),
  (0x43306a2c303b222c2b2e212d3e62d1618,0x4000027937e7d1c32a3e687fb4c299d280004ed080004ec4567df1661d7f1d4cd921ce71a3bdd4a115a6f218e9008d60331891473f8ed78c91e71a3eef4a3e69038fe2990b37b4043b0d71a59023202ecc35eb9720aa0540ac07b88c7191ec08c4200004660be180008cc100004530200008d205c4c470b7f3da5115060703dad6d25aa44ab49c4),
  (0x7496748aec1727cebdb3566693c57,0x28cbf7661622e6350e563e6898e140024c58ed9058924000024455b866f0ca958e14002595439270294d099ef1243a952b3de24875331c4f4a12200004588000e282b0f2c73fb248ae947b8a52a554bf39b916e684ab30b18c8e548ab30b18c8e642735084156a5ed1000012e245c394224),
  (0x93b27a652e4f2056a4ea648993307,0x1088c0002a463cf7709a1130000a25000004c8878c7592850c00029479f50e40b32aa12a0991dc67155d66000025216020a92b3e7cd5ae42084c8b2a696699b81570f214d8083fd21d76e8092b2a5bd7598f02bc9c92989374332a2aed3f6d5a9),
  (0x313037430d11173c563a4420244986258,0x8712c89d7b5253546acf0ab942b4539ffbfd1164bb1773f4e3c9ca34c09570478170aa000034e402a58ac0000094c100034dc02b2000025104816ca94d800015b2bcce5dbdb6d54912616d2599000004c424404076d52c22600014a000027c40000299a080edb2079eee12),
  (0x2b291a1e212e204e4f585aa43c49433a8,0x98a29816832ab8f2b49e9a5a2ba262b45749411c74932570f7722d32a3a1b410000e0e02f19fa526c840006ab806059fa526c8b80001c0c0475be7e32de49000004e8b86652b11aa88a8800014b0a28000528001aa20190a11e499f7ec460b7221579cce98a4a28ec2156edc74ca2956a4335842f8a9c6353d51629b6d31),
  (0x19699048302e15215d7ab15467262e218,0x2b53ee92000022c40007330178865d492a57c06000294000112200039880d0432ea49800072f01184990bb29fa68b0943e9b79058493ae6082a1383e20a8800009285f0600024a1882a4f830001230a31c0a00144d10513af5210be0300014af831c3a0014af80c000518bdd76fa4991f018000a116385e6d12f8300012a2000014aa344e79b31c1d61119405507e80e53285cda92),
  (0x40ad4c27d16119988cfa760ba31f7,0xb5c8b009a4254d2f7b22fd8fc072998e140025c78d16a263828004f3822d49930a001349f3ec6d64c28004eeb90a71319707498e1400249797bd3e12a57bd3e1321d613a230622eb324dd753eb9ae9532ea7d735d3080001b1601242fe843a42fe8),
  (0x4d4e262950a3542c262e212b291a131e8,0x131c0a00144a08627a12ca0280052b2bc499b366183ab3db2343e8b62f4c8c70280051344ec4dad4a7800014b29b1d8a0014b29e0000518cb5b4d2899253c0000a116686bc092a5b2ada775996452dc0ca66a8ac3ae29ac3564894cb25365f99b769d2deb4d46965119652468071a),
  (0x2524551b4319232d9163615c35345d3a8,0x21eb937c93a56fe5bb3000012620003844024c1491fcc154af80c00052d1cc16f107f47f726a72668320664151000012582c70a001258200004ae0ec7acf249f018000a1121c0f1300110a53e8300014ca3fce847f66339fa0c000513ea3ace8753411d132077746488d8f625a3ff8f96380a0015b0a1d28ebc8dc443ea698341dbb31),
  (0xbe95c18c4a451e1e57497f49192024198,0x1000009885f03000131080001278200038d402000026504746460000ad91f00c0005533200013e2451f21674c000056ce8f8660002b684000274674c0000573289cf1b8e0280056c000026c66d81a0009b149cefb3a600002b5fe89dd64d19180002a94d39bf75cc3dc9944fd526000025e10001c4a01304a51930000533943fc12a3260000a24000028900000a319eab56c68c00014a7f7263f26114b3549db40135e24df233688e3a),
  (0x2c6e8233332730333b5a5736617393a18,0x261870efb49200001322c705000991366bac3b28c8c00015b31c1400279470a5bde065a646acc4e6cafcb0d5989c599b98bfa80fec92065295a27a4794c73a1c29e6478014a819490041500000311a008503292012080000311600950329202a60110a0652409a800000fa20333926abe79040c00001a0d0054a21787855c9310a600000440808001a0b00540b587ab0e335111800001288200038dc02703caaacc9c97f54edc4),
  (0x4e3f353535b5101421306f262e2630298,0xb000004d8de6071c114a89987198ee3461c9b31ba1a47a0461ddd707147fe46e4d8134897119cb00011b196000236480008d7cb00011baf418c66b72439852614420380cd242185e199c4a958e05000a500000a6685e199c4c6a037d964814b21456f4c6a037c2654952c85150530909c671d9),
  (0x5d0a5f04321244d8994a14cb99ac7,0x375512f3b0d331c140026c58d42a48c985000991868c0faa5844c000295930a0013cd34607dac4ac84964c28004ed8fde7ccccc396af7a48000026443f2d0c9501000296808002796e6cd8aa6cc2cca3e264686e6a1fa985b51d9242bd4f1a64314b5b73f14c000088841aa8a86daff4024),
  (0x1a44b9439effcb566f66d48991a17,0x4b021dc11205c2b80e262c19b200001322c70500099100001390ebd544102c7014002a990e928064a0454d5dc7050009a670b6a13933b056d41b2610d4ea400008e41c60e928063a04460dd5401000a11a010005133d245ed2740153fb667088e2612a088e2613288e2012),
  (0x250f0cf48fd7194b2932928653297,0x1480c5448100093859a854b000004d8c8100092874607d51300001230c4db51dc9325471e5980000971311b51251f44145cf54cb434d24904e3c25401000a51d928a450cc2ec12bc64287645d6298a52886a49a4eaf09e624b52a671099),
  (0x56516754944e365759303f26262b2e0b8,0x18e280047c26c6d04a48dce380a0015b69ae717a6a63616381400296069f9efb351cc800008c8488abb0a261952c64c00014a00008b840000299a25d85130cc00008a8516aa69439a54a6c1d298b6bcd09c80005128354941215285240002961673504b57dcc324d5f9cef93cbc24ec1c1fb4318f2e0db89297e2232328d93a042b522ec73f4799ccf0),
  (0x2424262319262b2920367c3a679c91908,0xb2c44a559b1faa2519976198244a96198244d29c1d2958657692a4255aea4b22ff2993ca9874d4ba09a063cf87a964200004560b1c50008ac17a7c7edf8f2208234f8fdbf1e498e05000a71e0502c7eeba644509a40002b64219405000a51675eda5d06d3e26331c05000ad650140028c7da9da5f1a28d35198e2800442080000508c4d31b3b3658e6d51),
  (0x51c149504f24464755192524141e3e518,0x4f80c0005129418325c2be0300014a000014a00001462c7028005188000050434970b10c702800508c84b7ac70280053323859f6089c7014002b5863ec5a73223ec587b331c28004a88c425ad6385000931853a4489ca3870009111e8264feccd212b6a96b3ebe93a5887ecb31685170c8d0a44000009d19144b5527020014ca4ada00e49),
  (0x2678d95853a64c5c7d3ab6765a717,0x126c521d8743aa58743b268509f0600024c580d0a27c980009113db9c16249f26000259b8eadbab2800009258aed6b2116958ccdf5463e6635beb44dffed646496d9eb6f6a48b6b895604ae652c643235619dc040b25a16830cd1720d91000012b0b1c28004ac25345c8364),
  (0x30403f3a185220bb86427147243a453f8,0xaedeee319d7291c2cc65750b2a11798cba5b78b1a662232e95ba8cbe98de0c58400008e858e28004742b1670a0c79000009a5f0300013a2f831c74002745f0300013309e5d2a7400004d8b1c140026c400004c4333ce58863828004c8b87527c0c0004f2f831c740027970ef3519180002b6162c6825468201f667c0c0004f21dd49f33000134b73b42d7ccc0004ed33b42d),
  (0x27302e1a843464572e265a2e2e2633268,0x460c11616495329c1584d2a465382b09a6474c689c00003ec80a9632191ab0c490083a63488108d73318928000029900000a71b249a875998e0280056d2dd606806537183c8854dcd68155c465f00c00056c8c9757d85294cc58aa2e53f33162a86201cd6809530651f8b12c892fe61d77e4824),
  (0x3d865d048650a43f9d53a5cadd1a7,0x4c324e290000099163828004c8c8a8da9261000279a5b4036933a600002b6763f79f0b363f5517b34bf434a4343f091929a9d0cdc32b628800009516385000951b8f8864963c3669d9951331d7218aa6d2ed772478cbccf84dc9cbd266a75f0c1a0fc46b609e8),
  (0x29181d6a24452b297c62b8633f5a5a3f8,0x7095655e8ccea94a59627a6be018000ad8000212c045a006c911fa033598000211c0443347494a8d9f1cb599029e82814cf8300012082101d2500c81008550b44470f9300012f0bf3b6220ac9000009e5f0300013c800009d17c980009687736bb9c0a5362c7014002b638ccdf45e8e5d633018e9b07418d8f930001270e84b97377493e0c000494337741915df9474129eb664bf631),
  (0x2b2e4f2e1481b4cf481e67245c4b72218,0x14ca5edd5348602b4d5b1b9800021b40464751a31a4dfb01f43a3cc903c5c000012383200001e6e01000047f02727c06000299c9a00009d19810009b866100048a0b3d9abe03000144800005134d00004d8cc08004d433080024305eacdefd06000295fee48904cfd0fa354d00004d33020013e2f6d258244945fb4660000859010000451808905249840012340bf3b5bd52be0300014b3080024581a676b7b684c4c12),
  (0x43454826244abe6f6d486a29414c50a38,0x19405000a5f6319c267c0600028940a1f75f418000a51ea679a93401e29dc938691aecccf80c0005089060529529b00002b67c03000154a00004014027494033140227cbefd06000289a02000538a35358f09fa0c00052d0100029451a97b284d8000049c2c409accd51300001250800005089ab07412dd0cc657d9800009084a2114095020009714e86b0e9ecd29e0000512843e14cfd4a7800014a000014a000014cbe0300014cd214cfd),
  (0x72414f3a22412733a2f1bb8fb54eaf708,0xa509dce3734d83c05d462209806863a4a019de013bc0129632191ab0ced009c023a4a019d6015809e4006f020000f770093803c13d01bc02c2d82300c8063c400004b20b1c28004b208000128408000122e027930c7028005242000049f03200001ede01000045b80a9632191ab0cdf008ef8060002b64a10000508b280a001470d0200093a05918cb31c05000ada10000532ca028005143149d37e018000ada84000144b280a001430d0200094418a351b8e140024f0466bd14c4cc702800532000048580e000040540200008df01120a99405000a268100048480bfc8f0d),
  (0x925a66b947a58e6a556a29f06,0x7d6a7f0cc820a0ba4915f5a9f9b30bb144c593a4ef523dfd3365512dee63a486128dc4a7a883524c6fcad096532febe88599f7504b8eea148ee1c244dfd58126497755dbd5b52),
  (0x6c8f444c3437413f1b30327b90c62e218,0x524000244526e15e4d382884f514d000096653c0000a59479364bca34a337719c975c14a39e2b0e28b885021dfda2d5a891a2f300450f1c884eaa225830089463652bbaa51c662a43652bbaa51c6631c0a7820000814154c2000080c170788000201061173d8d3a7f2809285d3a9422e7b1a74fe50123080001230e30b30f73508b9ec69d3f9404842000048430000051200001422689ca84d321f5aa023318283112),
  (0x4ca451aef8cf133c6cc1946698f67,0x95616b0a4a3a55a3f0b30c4470f19000009e400004e8be0600027445caa6400026c69c00009a6928cdecac4a7930a752948647aa48647b44c32908777a5dac4eb93042d68543c925927322000024c5f0600024c46a065dc6de4),
  (0x749dab7830cfc2b4a33a1528571e7,0x2850b61abb4631184932b95913c5f33d722de484dd8f660c64453dbc18ab41efe03148a3af1c50db200a33c00e942000045a0b8381d28b8000045608000125083a52421ee048ea95f018000a500000a668e048ecde82e449223e851bb3379e6b1296b67da05ca64351674),
  (0x42291926241e212915468c3a7c5c5b358,0x400002697bac46b92930f448f998ecc9a4a900df024e5550263329461da4607a2c49561ea00ab313a5084000011b0bc4b63a2000025c5f0600025c40001190882db97192421e2ea76b78d2a500000a65f018000a6681753b5bc6991f018000a2455c9ee078f2a0800052cacddac4303922344d5c9e01d572),
  (0x4678f2048ecf2330766a44c9127e7,0xa37272d26e1c29149960236ab722ce244aa275d6600004430320cca51b00234ad7229026914152c30af7549e000051352562364990f46f65995201be449caaa04e66238793f52000013c800009d17c0c0004e898577a),
  (0x99671e233a273c259b212b29546ca3678,0x12a60000512f8060002b6a02000508883bcf40d95300002968080014cfaf31f1323454ed47dc9f589800004c4262886b1da93a884c000027470c4e9d4ed49d1d2674c00013234400013231a6000099188028d2ccc2153164a7d7d75a42cdb3637113a660c240a000004720993529c000099149840009885f60756a7000027900000a57c060002966100027c6960756d38000134cc20004e8d84f1392),
  (0x7a484d503a3e46504f0e121a470f11938,0x9d0634e9b940448a59e10f3c3aaa62264ff9e3166dd19f7126baf3aaebb25da74e44e9187da3295e5af13f631e6e779c29f0884d7e2712c6ec35111d376cc79c1fde72249a141c688081f64a7b1522141c688081f64a7b19e0243c09d80782640d40000636401184bb8b42e529e0000533800002761638000045302a378a),
  (0x3af934756b95b5668132c60c1d2b7,0x4600c14200004442f14c4e89f2cb3b492c00004688c312c8194e782906ba9a3705391b5a65c14ab7be9547815f6960ce63300554e833cd40428684fdfc964912e410d666c946f39913eea55cc2a506737279728626dac788cc1cf999090),
  (0x262b2bc5561f262b2b3033151f26262e8,0x4f7659fc493e6189662ca7769370034f498d52ce3490c8bfec4443252c643209ab1110d230c4e666652c643201ab1190a97350872a5ed12ee385b1251d8f180ab285fefd068d32cc2a50f39727b9864f309ce60caa140537da244b2d2224a61896aac96edb6fbd829),
  (0x148b8a82a190784c26171d67ed2b1a85402e9,0x3ebffb78a6649d82824bb294f00002964eed09c59e9ae05dc449487632689b93399f2989d28d887af92acaba1bb6596ff8feb4299d0634e9b94044a0b8140f02c0fa84e831aa59c6921917fd888c152c643201ab1150a96321900d5888c152c643201ab11682a2fd20e489d0634e9b94044208000226100004420b000008ac1110e510b2927418d52ce3490c8bfec47c2a58c8640356222152c643201ab11f08000099152c643201ab114822ae51faa5394e8b1a74dca023a18900023a149b8c6b0295d60470e8b1a74dca023618900023614d4f526da5a44c695753c392e9),
  (0x1576137c50242c2629ad72743e259f258,0x40e942644e9ca01c4406280038880aa9d2889d2910c89d394038680c500070d019024754cc800008b170b3ddc1223e7f12334a23e7b7f333e3cf7dc93ec9341e36652ce3490c8fd8657c0152c6432356195f00420060a132274e500efc0c500077e0554c144a0c89d39403bd0314001de81a60a400002661c1136b53f513d4899d300004f8d100004f8c69800027c7cd719b3bd320854be12),
  (0x2a0b8469cb237d7ee95691512ce2c1109a509,0x2931da00104bdb0d9f454992ece811469a4006124158340749403316009a000033160089f249d1d21296321900d588ac152c643201ab1190a9671a48647ec331200a9632191ab0cc4802000089604437358c44911110c8a9671a48647fb0e5203152c64321d58729015d8cc2c66cdb5312000013cb2474e500e4e0324001c9c055a6627f3801879514d3322a59c692191fec39280c54b190c87561c94055e61a3ba8c8cd85c675923a72807230192000e46034a55d3869e3078e2e3117e1b3754d73dd44a3252c6432306ac4f36b4c57af98174571464a58c86460d589a652c643201ab116341117272a103bf72b233aa3187cfeef20f4ac2d6357d3ed01da0f183893c5cdd9395844e165227d57a9cfa59f58b162b1),
  (0x7157485175af2f2e2b2a746b475a832e8,0xa100010282e828001249b6fd71597427c0010182a919fb18599d05000246174a27e8987414000908561199924908b9ec69d3f9404b8c4df9c852cbe2500014a000027900000a5743000216115c64be014c776cbbab952a16d977572a664fd3cecb25738b2294a508b9ec69d3f9404ac4c667f575e73458ed00087163940021c4a583a284000428ad5da5a125263b40020c7272fc75aa6542000204690931daa00144abb39e27aa5e42f9f17139),
  (0x1a9dc5633158b8b30772c1472ce25a2d9c5f9,0x4843a55b7536ca9400002997405000299a455b7536cd2ff163a4527cc5cab29b8734bfad70c94962e52912339881074300021906416079c4e8280012cbdd18780012c800012e30800085c174140009385d05000249046e9d48000092400009517c68000925d0c0008541000024a1000024704c496d7414000957ba30f0002540000931840004260ba0a00048c2e82800122833546276000084418296514600020f060f7458d3a7f28097183dd1634e9fca0241066ec5a50800083417b86c4712e8600041608000126200004b426345c53b341ee8b1a74fe501222e82800122308b9ec69d3f9404889021944e8600040e0800012c8d2f34),
  (0x270b85633130bc5c533097838b487a58523f9,0x800002897bb2739c36a5dd8f59f79799ed9e4ad6a4a78c711d6fee65c157f76499ed602189a4f2fe223503cce86000417021c072a2649d09f00041502a99eb7179297427c00104c0d233d6e2f25348041513e2a0002645d183d8d3a5f9404c890000049c2e19ea693e2a0002797460f634e97e5013c800009e61173d8d3a5f9404f2000049421e90704be228000ad7460f634e91f94056ce8ff95919993b59a5eb4c00004b88aea2024),
  (0x8bbc1c7ec129242e192a952b29583a6f8,0x283dd2634e9fca024974940009263d2dc4940180c22e7b1a74fe5012b06ba4c79d3f9404a99269ebacce019544c00001250a963219006ac49e0bc32a9000009917c540004c880001230a963219006ac49a088179a9212931e04b7fcb1f8caaced5e4c7d30a94349211e7d684a5373e116354b38d24323fff6295f649a150331cd5d397cca85574e5f332963219006ac4ac213fbd1506124e31622b258000026c400004c42b6b27aebd2),
  (0x234920f0e81049b274f20ac3a37598429bc3fa33a,0x4c91d3940394c0324001ca601566eb9efd9261923a72807288064800394403b9a5c83d52a1186332fc728b983dd1634e91f94056ba014000ad845cf634e91f94056c2cc7996ea83119ca32fc97cf36418c590d00081b01641400206c05c65f9356c082319f128000a25d183d8d3a4fca0289475c70b9d997c4a000295d183d8d3a4fca029400002961173d8d3a4fca0296958e173b335e8f77d814936e5062eca3711a0f7458d3a7f2809085d050002421845cf634e9fca024211004058c507ba2c6a9671a48647ffb12e2e829632190a6ac4b8c22e7b1aa59c692191ffec4b8a963219006ac4b8a963219006ac4be0a8e507ba2c69d3f9404a8ba0a0004a8c22e7b1a74fe5012a200004a8a000012e822d9507ba2c6a9671a48647ffb1262e829632190a6ac498c22e7b1aa59c692191ffec498a963219006ac4988000052a963219006ac4b6089ce5b3e25000144ba307b1a749f940512907ba4c69d3f940488ba4a000488ba4098d4a6f8a9632191d1ab14b29ba307b1aa59c692191fffb14b29a963219181ab14b29c22e7b1aa59c692191fffb14b07ba6c6a9671a48647ffb12cba6a58c86429ab12c8edb3c209),
  (0x8e6958e93151b456a01a9d90e26462806b109,0x26354b38d24323fd87398054b190c83561ce60130f03a4a01828801a8000182880112aa2634e9ca01ce2010001ce20152c643200d5896854b190c80356242152ce3490c8fd8609e0054b190c8d58609e004000094c117e7e92324a59c692191fec39bc03252c64321d5873780579d0ed04a95933a7280736806680039b402a792516a8cc9b2046c76529a963219181ab14baed76ce5e9b7412ea3aa5f11400056ba307b1a748fca02b670cc2e1f199722e4f3c1a0821198d3a72807308040007308045699a2648e9ca01cbe0192000e5f00ab54aee12471c553b6532474e500e5b00c900072d806cf0d25e4d3f11400056ba307b1a748fca02b675a1d2f4159f3634f7e529a81198d3a728072a80400072a8054b38d24323f6181980152c643235618198017015a168),
  (0x484d787e784d4c4b5992535d23a080f08,0x12e48dabdf2c38967115137f087cafbd13da4498e05000a671d0ad451d85a993eb6299405000a2575d178fa61a92ca434f47280a0014b5a06100dd1c7c011cfbc642af153d358f3e22e4544578a9e9ac79f117233b94fad2fc1de3e4b1247b7f3b18038eb54d0234529c22d7fd00052b63964bddf57ecf6abb078cf16d44c432e0c91a69e26cb97299f20cbc0d3130810cf600398098d3a728073c8058d52ce3490c8ff61cf20175c0a4800001cee0152c64320d5873b80660a1000108e02e8600042380b1a74e500e7500b1aa59c692191fec39d40330),
  (0x52793c656d1a635c64ccd9c997157,0xfa1e8e7bb3316e4da4c28075912800002844c3d11b166153ca82e54d22c1793bbc9c938272ff8b008ce7b1a74bca0222136e5e2cb24bb254804ba63c71514e23b498e05000a250c366e8965014002959614735a332c35f67591e5942a0c7d337650),
  (0x2f0dcc2fa7fe8516850d0d4c6775c1d894489,0x135ea000888653b2bfc7aa724a898fd6c3f822a40002344f9ceb79b6ea4498d16bf4001163163dcd3a7e50116318000458c5cf634e9f940458d83a119674935e1400144b1ee69d21e50144a364a00089163e4d3a5e501122cbadbd51bcfca53845affa000a594e1163dcd3a7fca029653847c00029653845cf634e9ff280a58b67a0008e62c7cda74fca0239a66b6f546f3f345afd000452d7a80022964aecd057fbf88a2d7e800235af500046d22bb3415fefe233c0898400008b410826200004560b1c140027c78550a4844d00011482c9850009d16684d9aa500000a658e05000a666800089c164c28004d8d3426cd918e05000a25930a001323613f524a8080014acb2acc815998e0a00134a80cfc12),
  (0x1485536f689f47133bc1a7198eb7a10d42729,0xe47e89eb663054135ea0008b4163dcd3a5e5011682d032db7432426bd40011582c7b9a74bca022b0400011582e7b1a74bca022b06cdb0de1f48b1af140013a2c7b9a748f2809d1a3c1b150004520b1f169d2f2808a41654db0de1f49000009a6326bf50004d8c64c7b9a74ef2809b18cb00004d8c64e7b1a74ef2809b18cb00004f42d92800227058f934e9794044e08f6a9793821f29d6bc50004c8b1ee69d23ca0264400004c8b9ec69d23ca0264400004ec2d8a800225058f8b4e9794044a0cd710097f66fccd78a0009e58f734e91e5013ce39ec69d23ca02796c540011182c7c5a74bca022306f4a877089e4a326bf50004d31931ee69d3bca02698cb00004d31939ec69d3bca02696c940011082c7c9a74bca022106d7714ae3f4445b3140013ac7cda748f2809d658ca7f00e167e635119600009985b250004742c7c9a74bca023a17e77e3e2dd1c9000009b1c8cb00004c42d92800236163e4d3a5e5011b0eb3b2ee9bb208a6458e0280056c000027c5b150004642c7c5a74bca02321b197662e2cb48c58f0e3299087b9e28c000026900001362d8a80022a1b01c466380ea98a726bf50004ebedda64e27be0aa51),
  (0x54295024c7542b2e241e1b181e2129218,0x52a500002b96f8ce5726ccec9a23ae6654a000056cbc672aec66c67285a675e0a000ad63dcd3a41e5015b39ec69d20f280ad2296c52444d2a500002b97f8ce5436cdaf2925bae9390d3ce337e6c67282f661d81afaa581afb0f1d2962c4e4d4b62d9024fa34537b3348609312),
  (0x1508526df180bc422b151ddb4317390300769,0xf6dbf97914db1ec80926bc280028963dcd3a43ca0289467c36654d96bc28002958f734e90f280a500000a573d8d3a43ca02968ec36654d99978ae9fa152a2b8ae9fa1536b2d4d2487f0c4b8065476189700cd101d2500c88802000c888024b25a0800020f054b38d24323f6190f0054b190c8d58643c0119b84332642468232e3fa9100004160a9671a48647ec321600a9632191ab0c85803e03c0ee8470b929058b739b7c2908a8e17358f3a41e5015ac7014002b5cf634e90794056ca59c692191fb0c3d400a9632191ab0c3d400d01035831546114c6c6bc140015a452d924c257403ea51),
  (0x6b4c4457854948dd5de02c8bf27e30358,0x31c05000ad9af89d43770c2c3b88d3424105788541b3c8ce6ca85209fcae67141a087a9bfba67c1f5f291800020b040018948011b73d5265587ea247a9ff53b13f4b2238a944ffa9d89fa5911c652ce3490c8fd864d40152c64320356205054b190c8d5864d4011ac11d2500c99802000c998027094b38d24323f619310054b190c80d58804152c64323561931004c928b89086d3234800004e8c254000274400004dc2d0d5f425af0500056b1ee69d20f280ad9cf634e90794056ce00004d891478fd3d72cd4800013233a600002b97c5b704667537ce448c2e372aef54f67fcf11),
  (0x108911edf9aba8ba584089852261709c64829,0x245c8b62421965dab335e500049c2c7b9a749e501270b8334595a26bca00092858f734e93ca024a1000024a173d8d3a4f28092874595a4e6b1e7487940532c702800532e7b1a74879405338000102c09d2500c52400800314900211656b5e0a000ad63dcd3a41e5015b39aca1d21e50144b280a00144b3c88aa89e7b1a74879405298545f48cc8436450004a8ba97e53c952ca7800014cb665000498bb489fd3b66b8bdc5732b76aa4afd4d5c141c864db73fd5d314cd90c27848a89119c171a9200001362c7028005338ac62d90741822),
  (0x296b75bc2a2e2f9a302e6159743e225c8,0x248da4ba3d3422a58c86461ab12183b1f988928454b190c8c35624105080c7e62252f0ca708b1ae7a9671a48647ffec52800005321b1bc393320832cf0d91e48da45f4d324c4196708ca538458d73d4b38d24323fff62964e83e6e08299722397d6552a44472facaa68454b190c8c3562421768451422a58c86461ab12e3a1148000095152c6432035620d814308aa20001262ef32cf646243cbae7b1a748794052b5d5a0049),
  (0x7e6f8ac7268ba8a22e500ac50260c8a904269,0x9af280024963dcd3a4f2809240000925cf634e93ca02490000242816861ca92845af52c64323ad58958458f7354b38d24323ffd8958454b190c8c3562561173d8d52ce3490c8fff62561152c643230d58906066d60b1526638500094418801030fa88c3421152c643230d5897c1661f5200001310800009d858e0a0013b0c22a58c86461ab12e82d132752d82c7014002b9b14b190c80d588090152c643235618c3801206cffe04ce980000adb047e78576596db77edc298454b190c8c35625504e9280630200611f9d27599e6493a80bb34ab4023933aed007a4dac5cd249e866c41294e116bd4b190c8fad58a593c94d174663869153b2),
  (0x80459180360944f098290d05b0ac960f03f255c1a,0x946136bd4b190c8fad58a59461363dcd52ce3490c8fffd8a59461352c64323c3562965184dcf6354b38d24323fff62965184d4b190c8f0d58a0862f6cfacdc54d90928000538bf55e2666ca89a1250000a516baec8003a69662e52d9963992bd20e09502000295feebac9a1a98d5db8cec952cfa3a2d324b128a29a6e5440000a547a6c794b153846b7e37590696bc140015ac7b9a7483ca02b666c5c80b134f33e5a81048899e22d71d4b69a53474c66bca00091163dcd3a4f280911209019a269d1422d7a9632191d6ac4b308b1ee6a9671a48647ffb12cc22a58c86461ab12cc22e7b1aa59c692191ffec4b308a963219186ac487027789a74),
  (0x6c120841e0781608c190a4121201e078a051205a,0x85a2f1b2865491945a345630209757b7c2644eeaa585a2b3b56d39a6f91f8346cc59d519a80002b646ea293bad18e04eaf42393235e14001422c7b9a748794050890e0c853ec9254b0935eb40014cc24c7b9a74af94053309280005330939ec69d2be5014cc24a00014508da2e8f71334a708b5ea58c8647d6ac51329c22c7b9aa59c692191fffb144ca708a9632191e1ab144ca708b9ec6a9671a48647ffec51329c22a58c864786ac50c33afcd45fb2),
  (0x271f4624d2991c5e291496e02463787886129,0x9af0500056b05394a326122800056c90a280005042d89c8c5934e291adc6919848a00015b182def9acc28a0001463a8a9bd49a9848a00015b19c8bd932473b9f07a67603db09b532efdd752a9a33a0000a514a04240206ad19d0000518800005280000518800005388000051c2d78500051c2000014f0d0b941af0a000a28553aa335000056c9408000a185be8c4efb465813408000a71f5e8872652ca),
  (0x2393933d6473b79b15dd409a2385693386e10043a,0x8e9280604600778000060460044c016b928252ce3490c8fd860420054b190c80d588088054b190c8d5860420054b190c80d5886d0151c267a17201d2500c07c00800043580800301f002000100f0094059e122000025b8152ce3490c8fd8603a0054b190c80d588068054b190c8d58603a0054b190c80d588690126e20f91928ce800028947358f3a43ca029c58e05000a7173d8d3a43ca029c7852c64320356219c040002016013a4a019048014c000064120042fc7f4195284e5152c64323c356296538454b190c8f0d58a594e117358f52ce3490c8fffd8a5194e116394b190c8f5d58a5194e1173d8d52ce3490c8fffd8a5194e1152c64323c35629454b190c80d588048040002194054b38d24323f6190380152c6432356190380100000a22041fa654dfa5cd29c22e6b1ea59c692191fffb146329c22c729632191ebab146329c22e7b1aa59c692191fffb146329c22a58c864786ac518a96321901ab100700800043180a9671a48647ec3205002a58c8646ac3205002780160e5cbda3ca12280005532639ec69d20f280ae5af05000572c7b9a7483ca02b994e117359452ce3490c8fffd8a1194e116514b190c8f5d58a119c3f44100e8222329c22e6b28a59c692191fffb14cca708b28a58c8647aeac533e224a8b397d618ce7b1a7483ca02b5af0500056b1ee69d20f280ad94e117359452ce3490c8fffd8a26538459452c64323d756289883728b3d28086329c22e6b1ea59c692191fffb14ae6b1e7487940529bf3f84cca1b031a1250000a687414b190c80d5887d0100008590152ce3490c8fd863f60054b190c8d5863f60045002c1cb4769f9466a0000ad848a000152310c35e0a000ab130a13f440fe65ce2310d7828002a4497a10588d70818d298c447f9e94628d659a80ded2e2b771),
  (0x321b8de7a3b190c86e379d4501162c41e52d9,0x853d28050569b9bd462576b089fb4736f60165cd5c027766a5a12788e89e43afc83b18435c9835e1546e7824cb23192ff7d94e1b4da6c42dbe372e08fa131f4f99e749bbf330ce4841c81cf4ff5b8dfff4908437a8308e80b5b1cc32c0d5844bda553590d7d93aa7d7be5f6d093c47606ffe4aeca889dee7ebef0a21ca66dd2b86a97a3cfc4f62c1bc31a900070011c0094b190c8d5860560042b0014b190c8d5864320061900127004a59c692191fb0c0a4009d2500c0a400a9671a48647ec321700274940321700277804a58c8646ac3027002000c09c00de8029632191ab0c85400800321500270129671a48647ec3025002749403025002a59c692191fb0c84c008000ebb009d2500c84c00ac0),
  (0x292026396482789c4447444c43444e4b8,0x1371378b9d99cb877408f140b0c82280b1554c7bf2100002230640642aae431ef111000022104000093878178a866968466248445ec0008f860215dca9f8a0de5152be2500014cc480011d0c1346241270a466638c24b576c2f9985d711740fc0665ffd77b91849698db4028016e271740fb567d077f29918fe7fbe4a0fe752893b604f98a8007f1c551c46e43ddd92f32648b8c7de06344f1d7e0b1),
  (0x2ee5e4356a5329329532e28652ab7,0x1483fc2e00001170b9851000012a2a5c0669000012638a0a4284a198a5365ec9ae225de0a6176718cb28d850bdd2cd5ab7a23f80ae6493c7713499255dad98d153708a116ac689ddcce6124a38eac95b2),
  (0x170ac663d241895cbd158ea26212f17874149,0xf220a1141dccf8475f11524cc65012525734080021217c7350b883e80020e176a3e880000951810004142f0157c928ce8000289649e74d94040c28400007dc117e632ab28d280002959479d36501010c60da590005323b2cb0e6754cb6c82309d26cad0095b9230468d649e74f65012b36b24f3a7b280956b24f3a5b280958359279d3d9404a97b7083d9447298122649e74d9404331daec0f86499279d3650104be67ed36749aecc77a14b16118aaa0),
  (0xe0d1d374267688ee8543e3035262f628,0xbc02b013e034c0b200000f7408c141f40010b83e107850200085417c300011d0be4ba8b883e8002130400011b0be02f4800004e8c080021105f0c0004642e0a4264a728d1f0fc00056c66a0000ad9d2327c3f00015b600007a604468322c6640000834198b264a692a60b045d839dbc439866c9929962974e52a3ae1608c97877504964e61ab3b6caa464f87c000512eed2b1aae9),
  (0x1d434554942b463e402b2e1a26272b338,0x2702d8a14600011509e5269a28c000226198df1849200002221a24f0d8dbf654b29e000052800023c4000028c68d86c6dfb33e31976154a4944122a3c4dc5531fa0a5174efc8cd462f0917a7cabd84c67c25ee41690bb361ee98737056684de388509138256bb9921c26395da93247c5f83e5b9),
  (0x452170c621a8a4fa2e189044c2f310b856339,0x13a600002b6460000091868106b92a3a94cd08e0001210c2230000af1a4bb5fbcf4a6111800056d183e9397e0002b98c1f49c9aeff00057349cb80009718c1f49cbf0001523183e9397e0002b4696ed67d9ea9a749700012a31b8cdffc024e5ddf9e17e87822eed67d74a99ae0300056c2380004b30776b3eb974ac665968fe732aeed67d71e99f0c000478bb2fb4477877444964e61ab3aacaa464f87c000512eed2b1a9697910508a08e67c239687291e63280799139),
  (0x2e39685f5e69a66f41481a2836696a958,0x4cc3277a36730001af8171aaa08e914035d020001e2115d35890a274ca01ad81857ad8295e9134e9940359027a13285e8f25913a6500d5c0c96922eba5488a82000144d24a000144c0006aa04437c5544304431a584001a98192ba8792511aa2aa342b4224c71013c62757f1b31dd6cd9e57186be5021c7eef6482482552f8c4690a11c00025219032a628be7b844509600012708eca267d58be51894258000494339600022306d09ca5b0b4c96a2),
  (0xce8424672947488bad2634332e212b2b8,0x6b81800295ae06000a65ae3a58a020305ae600080c169a9ac99335c74b1404020b5cc001008232ec7fa2421de57cb31d205010d0800043421d8fb84862136a6b3340e9940377023656a28c001ba81e25379fd2481d32806e6067089d3c0a02745c3632c952000029654c0000a58c001b88100001363376204b26788d987b2928edb855c6a96cc0d2321f3f3302e60e8b5cd30d2189295c354ae5956ff3b0dd69),
  (0x130b0683319898661d1d1e0c6b975b7e1aa59,0x9470ec489220cea5e9cca4948e7c589fa5323ad80ab2fcc6c75b00a31f984ea5df6c9fdf92eaedc7cd40d68022200fd703c59008000d1e02748a01a3c05d1e38574808e90500f040820251e385748135cc0010682d01d228068b010000ff8291b7ca361802209ae3a58a020b04e9028082c1000344809d20a01fd04e740b3aa83b42a2135cc001048200010482748a01a1c040003f6088060f7610174bb2e226b8e9628081c13a40a020704000d0a027482807e41000025c43899786bd2869cc8921074814040a0800040a0b82ef7949600c3dcbf62),
  (0x183e967ca91f2749312b2e2c3033151a8,0xb40fb0a280008d848930a292000232100004642f7460c6fe0012cddaf749ee8c18dfc00249000024951849fd12f7460c6fe0012a00004ad232e0000a0c11762859ecc9969b6898b80a9c4900000991437e632232a551e07df2b4cb6c817ced216b886d8f1e61c7c5cba59275e101fae34a1b193e91333cd21d42b61768),
  (0x86bb959e29f1d3cfb7fdcb706,0x12a64f924912db345b64c5763142574c345023ef6cfc904ded9f9210a0b53b322546aa84a4d4964dcffdb0e2e530d98ef2cb1a422b0e485b80465aa8c2d2c5737ff4226c6f81a8cdf49e634fa1d011ec8ebe2640a6c223718f20),
  (0x86bb9a86ba5a6a6af0bd56b56,0x12a658424912db34e6649b7631436d4cec9fd12bce92249f6bdb371654aaf6cdc5998dc142760be898ef3828927ebf23c0195297f7bff794b96fef7fc9e9a7250476e4a10000791360ce8),
  (0x2227313535203251725b7c453e3e3c868,0x571df31212a630243228d74e16fc349256ea8d21cef2138f8ff023a88dd03aaa04f01ec2c94241000041a08417385d5d90800011f0b800007dc132a32b54522e0000092852e8a3edddc724000027448000024617368519cca4114916f05f3208e5acc551d42aa0a15fc5174750aa7fc28ed462d7e12722b4d18a8100027690003ba0becae590c96ce3451),
  (0x5e3b3d3b9b15286a735d97303f5355338,0xa240000911a2b8ccd309f5e627663e0740f088c98b5622512a408a29726f01719188ca18001e30630c000f18304000f18397b1aa0c8834504a0eaec1e8400008985cf600044c3637bac9139e300026c580000fb087f523859274c60004c8a3355db4909a5d3180013cd278001ee100000a5d9678c4201e6d595d3dee3c9de461fe6d498398cd76000788541cc7dfaa49aec000fe270ce70fedb944d327dcc0739),
  (0x8d4d29212b291f4a26302e3c1a5154588,0x800004f2e78c0009e612c0002546c4664094c40004d352c951d7c66ddaf1a55d35c0bd2249571dcb31654ac772cc599920e8d14a38001fd06633a0124f0d8573654ad942a4b2d373886c84bbcc0001f50540f050498e0a170d7e0007c4171233a48a12c00025461dcedd7a64b212c00024c5f9afc31ad2),
  (0x54ad72b80690d2a4cdd214d5634c7,0xb2e3b64baca576b63e5b48c66786980f32e707e4bf4a018136177223dbe66de8e895f9f492538001cb405b6bdd8c8654e00072b01b7efe93094a6e5de6bada398000203063239a277e268492b730259952000721016ea1c9c532a6847000090844013a88884b000097175ceeb4),
  (0x53262e19262b294d8b4a71f8748ad52c8,0xa573c60004f261ea9b8b33bb1924d91e5d94e8b1d31532b4a45fd8ac4a958a46ae2c9c113a62da6d038000020481646451000012b0f0000048a0800040703302db49200002521c776592db2844600015b000009b1553ea54674d218001fa819c30003f5032860007ea0630c000fd40c200020081535a8bf2cd0898000512800002793aac596029520007410194614f0000a56da666113c1734860007de0670c000fbc0ca18001f7818c30003ef02da8bafa3d2935f349a464),
  (0x49cd49981094994c9137093263a57,0x692ff9baccd938e00093410000133086b0ca12618218faccc447b529a00009e47a2356a68000269b5c9bc899495655becd2d4fd2958673d9212ad835d9883079455273c60004f2e78c0009885ca160ea69800004f89aecdf933800013a39148f16599cf18001362e5b3569218283912),
  (0x282b8c0a849c18ae3019a0cfa3031a1cc05c9,0x45c000007cb015601c704000102a02e7e00040a8080007c9010000829012fea139e600048b02581c806828d1422c000261042078000189201000025b81158a10494226000144a30e91800121c0983b47b5532ca1130000a500000a500000a1173c30002845d230002428100000a0868c8f6aa659b1cf0c000a674cc1ac40a50c531a9c34734687bea6088e66c9e70004ba0a0000098c1332d750a295010002969000381c032f4aec6962ae630f4039a25ca13600013e2bb364b72c6f508ce78600050890e9180012a83663edd7952ea060005332336297c51c6b9ea06000513ad224063b5e11),
  (0x504b554f518686604e525e602014233f8,0x3d9361c6dd07c2f836b1b90ab5f8692c8d882c5348c6dd1c2c181eaddcd1118dba38454a5c56c7a310ab27a90dfad6ed56c49cf9b478004f2c8ecc71d6245f1dc9ee8a73e6d1e00134c7abf4df6d6dbd24585f19d18edff9eb747bf556bbc21882363172626cf941d12244c5e56a95f273147e2973f9c6e937ba97e919b30855aef3ea95438605e8e6cf186570098021cc021f003dc040003874033405c0),
  (0x64b8d9a56b1ff680e9d37bebdfc67,0x1fc0d231c7bf2f02e60047bcdd473408a8e6826792f396c84e67f4853a45c6831267f4853a4800004e8900000276158fc78baa3ca492a18fc393e9444be86857df0733183a18e05f39544634112e9c150115040004eae39d33e6c33dd319760fc1255c961fa08974ede908a899c8f5ed5dff3031),
  (0x29832a29141e192623141e192a5226348,0x57978070b4d2327c3e000296327c1e000295a9969098fe13b71cc9dfe5a625534eca132b2cf446cb3d25c7e13d92a47e13d934e4a132b2bf44acafd2492844f612a594f000029547e52b166588d40fb2928adb8530aa9),
  (0x2319262433cbb2d49b3a3a1a26343d458,0x50c11640995709a4c50458c24a3412d2b370102c0c8c1420000468be180008f85f063760011f0be180008a411b8beb424400008b100004742c68c0023a1000044e0a88e676ad4900002245f0c00046c2f831bb0008d85f0c00044a0ac9c305054e5f06376001190b1a30008c86468a729fe3aff0444103ecfff76f311040fb3ffd830c6a385d0aa2b9b63223dd95d8767392215778068f3904524d43ad1100f87f31),
  (0x998e91244c2c6f4b4a14246e5c2918258,0xf80c00052be0c68d80052c10003e502abb85e4c000048420001f181c7adae001f181314835500400289a400012e348000f840c2d4ec949915e11019a08001ee816285e3e92a531a2725999f0001ec817b1bc001ec81514735410003d702c55dc1a2608001ea81514c340d9a4aa888e20a5549f0300013cbe060002745ee1e56a0000134800009b1562c76250e3412dd3335c46931822c812),
  (0x158a444490b85858731d12912abb6104c6969,0x1333e6f27067536baea75324e3738d4a7800014b2b6c5a8263d6c54aaa9b72033249e8100007ee058d6000fdc0bf952e4c82c806f2eebdcf9082064a8d68f3743a622000025e1634300097866e10e7d6f19ea894a78000144a1143d0003ef02e0c46e10e7d6f19ea8a537c36000295f018000a500000a65f018000a317c18d1b000a31820007da05f018000a2846d9e2b1dcf273cadc69b151ad1e6e874c5e8001f48155fecf9441e3fd4646340c002897a0007ce051b58c9b21779f0e2),
  (0x344d435e53182129192285212e1f21258,0x4c80004eb2682c4465800027c5d78b5d2000013ccc8a650194d3465800026c65b791ea5d34800013b0b81a422c20e692985270e440249b1a311659a7159a48e8e2b3529be3d00014b29bdd187e00052d2b8acda31f96c931dd250e425322ad85a2b7ddb449605f76d12),
  (0x424b7048291e252629262e2ac28c44798,0x131a0c0026c584caa48c9830009916585c3aa56340c0029593060013cd2c2e1d9930600134d80cda926a9555822ccd4a756962839139284685240645935a5e7d31bdabca9925d2f38d045365160e860a400002698cb00004d8c64e8740009b18cb00004e428b136b53a00002645d028001322000026e19ca891b63a050002799c26e946580002698c9d0e800134c86cbc92),
  (0x9f31bc17e4e2ad831e144d7012a47,0x134cda467bbc9c408ddc575d1e59ff926858e24675c1e2964f6224b8e35c4a09df518a90e35c4a09df518c73808e92806068061006040001ef8118279d3500c09008e613ce9a8060380490262740a0004e8d0300c91d328001362cd6aaa56340c00295d3280013234d6ab3a65000279d09e754a5c9404992a9a1559),
  (0x6f1d56ebb61833738dbc186b19527,0x100030e40278282840030dc02eb058684e0e388609100001250c2001866018f2e901b24c681800512840db09372b4b28060014a7cfe11f2335e619fd05e17dca2299f23d299cc8c99fd05e153ca958d03000a5965d30dcc4c88d2a0bc6e706a229aa323488959d198a061a100aed83d2519f298814cc88890f094d4a92000013ca9eb7ee2a4372),
  (0x4086404e4c482327313040683c45430d8,0x91bdd106d28d9c62a4000052ca9800014b37018c47188c10c673d7d482cd4f628a4a373e1353156e5ff713c81e0d43e140573b918d73b3e214b747eb718441b32410a1f3546425c794ebf82914e840562b5c9249576f29b4288454b29e000052d12bb794da1442327e24ecbf1efcc53155cb1077a5902514d250d1e41bca0ce31c0),
  (0x7da682968e9d265f8972b6654fa67,0x17000008d85f017a400002745f0c0004642e0a4264b1a03000ad90468322c66263418ed3323459325318d2b34e52a3088708acd394a8c1f56231de1dd412593986acedb2a9193e1f000144bbb4ac6aba5e44142283b9a708e5a22a47b8ca01e64ae66e4a10dd95fa294c3b9324),
  (0x35623f4838d1953557575331303a18428,0xb31dd526238467c180009258ecc7757de8811808cbe9152404e633e0003d902dd856c9111c31bdfe672c9424e7dc0009e61273ee0004e8c24e7b1b7c002746776c75e65d2800004d2000026c58d06001362f18e0491e7ccb582d4e239846c63418004f2dff34e4ad2530400134b2e8030ea1bf29820009da568030ea1bf30cbf9de26ba48db6e3aadb726c9189e7237b846f083c27c300011d0be4ba8),
  (0x158cc564021981083a562ddc6be23d20ec4b9,0x27b6adec1e932e04d3d8c9398ed9b9bb1a4f873c5d80f95006300032c40274ab3a02d40740032bc023af8b3099020000fcc0ba00195a01840bafa7ba4bc82780b5f4f7497909f0600024e1700006548040001168258c0bb06b40889f2600024a1940007da065000ca7008f495dc3f15a21893e4c00048c328000fac0ca00194a019cb00020c81d42660b2c5ce2a8a72c00082e0400020b81634060015b2079a5330d0ad4ad71111b2ad3ce6e63c32307ba74931bdf000a9183dd49c98def800548cf831a1b000a916340600152298d111b2ad3ce6d758b238d0180056b0c6314fe7afb0abf6d888c628b1e89991c96b1),
  (0x37413e2731353b42414315151f215db18,0xa5a6ff3de84c4545465ff2aaf581315872856259a7ed467a000aec85172098cfad2284e0e80e573c923aec0f2490088a95c11ca702b1f43196dee8b7916b8a312e61b643e2d05fa519de504179421ba6df44f0e26c9294f00002894218efcf9916529e000052800005280000532c68180053346bf3e6459),
  (0x2b2e212b2a3a202f7982815d675d55358,0x4e786a41f327cbb4ab50ea657d1c4911d7e9799d927844f477d243ad1bd4a5f604654aa8e829099ff750c84c6860012a34000327e00867fdd432264830009319400327a00aaabd39810a49920c0024465000c9d8037719f48f339634060015b2b31b8572ef04663430009258632f14c8161a18e3430009531978a640ad68c66400326600855c411ee91426093a246be4),
  (0x293e4d4b3447aca8151a1e21424c245f8,0x140bf2ee219800011e26fde24929a000234572cd31236534000458d22cd3123660001d08130ea23a42807008046835a4e99d385010240ce001963006680010240aeb57b98974ce9c28080e067000cb08033400080e0695abdcc4cdd94260bb28993409d29119df250000124892a3b96ce40032aa00892a3b34cc41d6c9f4508b9e74f85012ca6c2a0b24),
  (0x292760836952502c67393329264e202a8,0x46929891ccc5812a39a09a073ce9c280862061151cd086000004560b9e74e14042f0321fa809100004050200038080e187ea024a6800100c0b3538f4b2ca680010040d329c7a5966e1418ac0fd2000013a24000009985422530953323446869656689164e2074548b271039da637ca65432a100009d5ca5e9b786a66230d892197ca69632),
  (0x86677fa621262e1a8f541e17191b321e8,0x139e74e1404060b9ec69d3e50101830c144748500e4e0200039380d04c1491d33a70a0214819a00042902ccff4b54ac68180052ba674e140427033400084e0699fe96d9fab344a12a99fd99197779acdee623892ca1273ce9b85013cc24e79d370a0274612ed5000009a400004d8aa9a7aada6104cce614945fed4d5313da240010cb7f52838a53a),
  (0x121221ccab0b954496ce728bea55d285a0779,0x1c9516f466040160198064249e8273ce9c28087c173d8d3a7ca021f05cf3a70a0202405cf3a70a020c4061724280590ac000021d058d30008741000080701000082f019caf465a0722940001290c2580004a42e79d385010d82e7b1a74f9404360b9e74e14040280b9e74e14041680c72bd19681c939e74e140401808000401809d214039f808000e7e038681f0a93bd0229d43a70a02004068800100202cecd76d1b35cc4c7a874e14042a0d100021507cfd120dcc892051a1250000a2500000908653845cf3a7f0a0284653845cf634e9ff280a1173e274f1404260ca708b9e74fe140528cde3ea47ffdf28c272f0000a58ce8000296700004b8ca309b9e74fe14053328c26e7b1a74ff940532e7cce9e28084419461373ce9fc280a318dacdfcf6ff38469400012a3394123de01a9114258000498c080020d040000299518dd5ae5f45cc673ce9c28082c1000082c182da70010582681f0aaf7982284b0000966040010482000014a5ce991ebf72c98d37434000925d050002498200040e0c18d700081c15a80db2f694a0000959100040a0b1dd80be43a39),
  (0xc3f524d4665544529971430668247,0x4000026c58d0600136362e5ea74c000056cf88a0002a94c63b6a1d92e4a970b3331a03000ad725435f1998b588f935d7934b26e237744a00000a25c68fbd364d94d0b39532c753a09924594a893a5325e510eaf2958b89a9d3000015b23ddb50d097254b83d9),
  (0x35a4a7104048454435291320a2a422378,0x1000012ca8d4f4a1173ce9f0a02561845cf3a7c28095418a7fd6f9283dd13a7c28094860f744e9f0a025305ee2921fd3370f13a126ae0012a2c9963a126ae0012632f555270200144d254d5da4e04002965b5244980000924460bd1f414812766211446222112508b9e74f850124c22e79d3e1404bc312cd7ddc6507ba274f85012b07ba274f85012d0bcd7017c59d32610e5245432c264a986a4),
  (0x48212b3874363e4d6769c9d2a566662e8,0x4a0000958b8a60c38cd46e9e922a1398be8d2489b5ba34641794a6f7461f80014a97660b12e07a88d5767941703044ca329e895ebbd18d20e8280012782c90ca2000024e1107414000934190ca4f8940005088000125090a23aea00000a6521173ce9f0a0249061173ce9f0a0241818aac54893f128000a260f744e9f0a0247060f744e9f0a0240817b8afa758cc22e79d3e1404b8c1ee89d3e14048a0c143d83816683dd13a7c28097417b8404192a0f744e9f0a025b05c7e49486462db2475ca9),
  (0x5b370fa8550c350a292d935524338204862b9,0x4f8d0001248000124800012782c6860012782b0d230e65ee8c3c00095741400095741400093417418d5c0024d05550acd7353083a0a00049902e8280012cc0c63ba8800009710000249058d0c00249056fd7a44000012a2e8280012540ba0a0004af02e01eee4a400000a661173ce9f0a024c60f744e9f0a02498183dd13a7c28095a064e33f7c8330000051308b9e74f8501222ee0de4e6e956511e3394cf9461e000493196e85c8b29a00012afb7634f0c34dc41ee89d3e1404890307ba274f850128c0be468da2c00002545e34cf12538000134ce000093165bf4aa5194e00004ec9ee9c1b80015cdbfbe9b50a600002597065582324b84e1ac652),
  (0x138c8ae411f0d06e3a35d4a2f4eaae1af3a39,0x1239da0eb2220bf0ccaf5a4a6400027954c30dc8cb1e536c8ecf9e0856031b972934abaa52d466fae3b9033f9276a5fac614b1118cc1250fb972633e3400049424287c16801c031627ba30f0002461741400091840000965d0500025d05d063570009741741400095605d05000241405729d49f1a0002421000024900002421000025b058d0c0025b040000952040000903015125b5ee8c3c00097174140009710000255d0500025905d063570009641741400094e05d050002404066e8c4ece8280012a34422e79d3e1404ae0c22e7b1a74fe5012b8308b9e74f85012940c22e79d3e1404bf03170ca27ba30f00024c5f1a00024c60f744e9f0a0255060f7458d3a7f280954183dd13a7c280946060f744e9f0a025e817ddd4b491d0500024440000911845cf3a7c28094c1845cf634e9fca0253061173ce9f0a025081845cf3a7c28097605c361f897ba30f00025900000a57c680009660f744e9f0a0251060f7458d3a7f280944183dd13a7c28093e060f744e9f0a025c81914c86659),
  (0x2b2e796d687b7ba22662692e1a2621298,0xb74a25c3ba5730ca6aa67ccf8d00012d0a8683200184580108aa27ca800095864800048c23ba8fe93e540004a43240002421ad47f532000024e121f000c97803156c38f27e340004943180064b4017c91ead84cfc4500015af8d0001230be228000aa5f247af9033191eae70cc903a6a019270062e47aab33308b9e748f0a02b5aee827c3c2973ba09ce21a67105e89f30c3bc928c30ef24e1240d36d9),
  (0x82483c3a9e7bce67664947406b4c2f578,0x1d21403896008000e2580232ed72f3f9cc00004b29f4c4724d24376fd7267081111825df88920e86331a18004b43a0000c29c009201d21403886008c4c0832418004ac32800614a005fa714800004c8800009f17c540004c8b2418004a43280061460074e2a68000279a64000274529aa5a6cd00004d33200013636b66a3933800613a0075b275c9b1920c002421dc5ce94c80004d28ce2e75494c38009519900009dd71b412681d3500c9f8033810d247ec8952b1952be2500014b4cc8952b19),
  (0x1486d6d08108d49e4e1493c532a482585c269,0x2957e67d733282a65247c4a0002845d183ce93c280a11226040026617784d5aa57c4a0002997460f3a4f0a029900000a661173ce93c280a66604002621a3c26adb44a10094e8a0cabba9c66c749400096874171c895420000a255e4a302f33ef19758f299f000cb3802ef07579652b897c1429a0f744e9785013a2e8140009d1845cf3a5e1404e8d107ba474f8501230ba4a00048c3b5d9d2c83dd33a5e1404d8ba6500026c55a2375e4a89a0f74ce978501322e994000991d2aeb82d95ebfe23ab6a6d90c58032),
  (0xcab5d5a8e69b84e297219bca0a1380a4422b9,0x507ba274bc2809b1740a0004d8c22e79d2f0a026c400004d88000098c163418004c60c1ee91d3e14048902e9280012240bdeaa634060015b3040013083907ba674bc28099174ca0004c8d1ea6aed3040013f0a41ee99d2f0a027974ca0004f2f6d48e2642c04e90a01c8500400072140112c59ba999c00009d866c6c30009d860f74ce9785013ae9940009d7b6a45933e2a00026c589063418004e4307ba474f85012f82e9280012f83e9d4926080026e17cd40004c8b3c60dd52b1a060014b304001350be6a000279a3c60dd80000964171284125304001310be6a00027743e2b4066741400095412237773d283dd13a7c28094c1845cf3a5e1404f30d094b0253a0a0004a20800009a563f2ebab2edb31cf5a9a6075c1243b7e67d732),
  (0xe898521912880542829a911cc7683dee9869,0x13ab28749ae19b9a49f24a68dcb3198dd0968aeb82444575c124b2f96fae65417cb7d7336a4007f800789a580c802000669c013a4a019a700400187e8018fa9f9ca4023a4a019a5007d4012e00499e307162b188080019a3004e90a01de6013a42807254013aa70d502903938811d2500cd08020003bc40256000003926009904fa95fcdc992c41000333e009d21403bbc020001029009d21403922009b5014f5b2b5e3bcfc4283dd13a7c28091a05d0500024681845cf3a7c28091a04d00e90a01dda010001dda012a00aaafc987d81d80d1d842283dd13a5e1404e8ba0500027461173ce9785013a3414107ba474f850122c0ba4a00048b02cf493b608272927947313284),
  (0x4fc122892b8ea55264ea054a0f597,0x9088912175f128000a57c4a00029979aedc193210895824c2296939b339ec0008a84844ab125aae2ebeaea6456146943888ff129495748b4ccd857a23d615e9511201254492a2bdac976af6fdb4cc2cc8a13e0d72d9f80089163650e8),
  (0x2818252c342d2b2e2028a4192235435c8,0x1b43d3627663d0aa2878fca24930f1e3db065251ddadd54053633847459f9939e8064ed2f032e7e975cd4479e09228fdce7acc612001f5f09000fb01000fab848007d94d74a4c849cd502223fb12086027c9b671484e096756fb83e2888800009287853ab7dc1f1444),
  (0x8dd20ee913171d7ca952856a4c5d7,0x4e98c0009f1c90fb75cf180013a2b9bc64004e89b933a9349e00012f0c84f7a9cf0c000a251d318001323213c6ba8180014a8972500265cdc32002692034084996a7a470929b872d0a44000009d130e7754cc2bb5364d22293c39b2570f2584d3265c9d352ca917274d4b32c90693e0d72d9f8008b848199412),
  (0x2b5448343426353320335045629080da8,0x130f30c3dc9273c60004c8b8dba00b2ca000013c8ae127b30a63d6b2de39cae6a182b8b96a0461fa351d64a0b0cc3130bf952b0cc3130bf9987efe80850091b002c81000078604ce401c9ee417c0ddc3eb2591e110960000047a0b387d64b23c222000024905cf18001350a80ccbe7afd023312421d318001330b0e8febe936dd699a8a95cf0c000a500000a65d31800131080000508d21fd7d26dbad3351),
  (0x78650b0b6aa72b5d7d0ab5250f997,0x28080042c23e0d425c8351084e28349286186ce612a573c300028c58a1eee65b321c361915973c3000294d50aff0ed30e12b6aef48534a99dde79a4e5187880052c270d8632653c70c6249cefd31bc6548bf4c6f1989aa09d4427a15109e8),
  (0x483f55874a28434b30347762404043228,0x139f066c00428be75514440020c5cf7e9d2473e0cd80081150d9152529c22e7ad9fb0014b11000865468b92e6672000e240986a870b2990e4d6b599cb67000e140b35413d000706058e1da72423d2cda31e522c1c23227c03920000134bd0007741121bc97948d114e00076c16b7cce41c78458632de7d3eb4224898929a95912063d55453561d9eb7fc0dcd46d028b3a0),
  (0x6f4764557c749253267d5721495e62248,0x9c8003b102f0e7c269ae770a88e2206e08fd6358f182460001d6814816c180086c17b825b1800756040002070461480000ea40800040a0ad830010b823108456ce001d381888004060bdd2a930000027c62b67000e940c440020105c54fd527100014232525a01d89a47eaaed66a4e20002899ad9c0039f0323f54c233cb67000e7408c1401a40a610d69d254400013ad90f76671980000965e8003970293570d200002497a000e5408827bc12314a624d9),
  (0x2d1f18cb673d0b6ab13ece57c7b40a1194309,0x400038880ad8c0038880d8139f80010182302d8c0038780ba030c139eb66c004020ad83001008200038680ad8300106c0acc1a84e7e00043c200010f0ad8c0038580880000419022b01d139eb66c004342b60c00434200038480800012e2b60c00417022cb99492946135b3c600289849400028994e115b3c60028945b0600216100008584872000e0e02f15e89a2329461373d6cfd800a5849cf5c000a594e1173d6cfd800a573c3000295cf5b3600212173f000212173c30002997a000e0a02e3538b16394ce7ad9b001070b9f8001070bd0007030191c47b69114ba18001050ae03001050ab569a2eee73366e5b3e0020616c9dc001030b62e5b3e0020616c1dc001030ad83001030800040c2311ed96ed2e7ad9b001010b9f8001010d1ae5bfe00202181a9c58afda674300021c60b67000eec0ba83584244e8ad9b0010a318001dc81937f27de992474300020c60b67000edc0ae11854054a9000014b2a6000052ba2b66c00408c600076a066ac5d18db2996ccdab52072),
  (0x6b5176514f3d47475b84505348500e208,0x12e218008b18f4b14a67fba5c71249caf0efb1f2a54a424529e000052cac61f11631f9fb0ae58c7b42dbe1f587d82d558a46586e0449233beb368c6d2bed3412294427edeb7f3423d5d1c44f7abd4c673007524490861a1563f0ac2c61b4ec54af80c000532c4da5de1950e354a299a3188735913a40b7cd43445763a629de39a9a0bc3c635e21afdef0619e48989d6c035c771153476c630089805d80),
  (0x3cc51484c909973ecd22440a24467,0xee514a4c0000498b4d5248189efaf80c00052bd576fd4992a178e048c689c8966e5144be51488717eb54cc8f16d46a2449514c364495148d6622354049740028ae665b030011e3c02bfb425c430011a23857f68),
  (0x4f72e364ca9e3a4ec17152ebef5d7,0x222563d4925194d986002795cc721c2195194d9860026997fbbef894ce8cc2f79cebf30e308113245f9d7470a52248b867cde48231be310ea48de98d20b3f5e6487784d64f352a5709ac9e6a638061282e620000246120e53800024219808009e656dd54e00009719808009a6d59fd),
  (0x1709c58525720e32e54e328f0734ca15447f9,0x1641e558aaf987b695e4813b599f73a41440b80b10107cb399888400008bc15b03001178200008aa04466088dbf0f1511670704420011682b8974a9368f46ed7120000134c6580002746325b30c004e8c65800026506410008ac11dad9960432e37c86453a000026c56c03001362000026306210008a419c869bbe68f152b3d91885b00c004c8c420011383392a4720d494d3644a32c00013cc64b6618009e6410008941942dc4c60d1bec2658a9810009a5721062f9bf32c3904f34660400276398001b5ffd8b30f57f8c4465800027219040023e15d9d5c378521b1512000013cc420011d0cb53a8b438c9b0dc534d19600009a86410008d8640e17d2c435e78048ce4b6618009d5c84755272d5b5a1cab1),
  (0x486554e4cb8f46874982e32955ab7,0x125479699a7183a48f111e9725cf0c000a57187c432ccc31e3a4f6491544d644f4d43c3a5139e6000498b8ecbfa48000048888283392a573cc00096443d53666663d53e8d9f4a91aa7d1b3e984b2f4502ed2f8929bbb16eb1942eca721f29),
  (0x25242249212e131e1b192234428470488,0x972da7864c929cd9ccc9391497529e000052cadb4e549a43646c91edda55d5153491523c8901aa58901b0d80a08dd8042427013703cecd226212b49d12b50444800004c8c22c000264640907154208c62844600015b23c61cc3bf45aab6518979a9dc9356192971),
  (0xd0c673668c95b46b01c0f23b38997,0x13200013ae8f30ffb9bccf4c0e3310d1e1200649000004c8be55d75774a956330891b8f98f6ee24a33972a4ddc494672e6dc4390905249f74cc2b37392b9350f383d0465b060020104201825c060021e11cc24dc4a17294f000028945c06002121625e2a54c0000a58c29c00026213ea66fb48aa7a),
  (0x2e262a3214182151904b575ea02f2e2b8,0x165fc83500b9a744585192b830504e52658c9d42cc4e613542869aa2707c35692000009a8489286ccb12a594f000029400004cc2000014cd14366589800004c428b11b3da6539500009f15ab28977cca642272a00013a33786c34f3294f000029653c0000a666400026c652ed2bcdba99df09c3459a546e13868b34cf84d946cd2),
  (0x52857d356cca48d0d54ab529e6ba7,0x5939cd91532c435f2491e2fd045565cf0c000a571aa057c2da61b679270a924584631ecfb9841a8a89020023618cd5774b000004d8c81001190c88d9992a268392a3e3ecbbb5a8c84a63cc78ec5195231e3b1466215b5871253400013ca65f85808ca69a4afef673029),
  (0x81012c74911aa94cccc1e46932ab7,0x9cf18001322761949cf180013c98777aa8ebb5724f4c60004ebe5765209a87a88b74b000004d8a83fb512a26718d0bf06c9b26e551ba637b80c33266b5bb294f37340b3a936c39cd3f5c98909888a882f4800004f319600009e541fd2094f11a17d859),
  (0x9e5749336b6f966c6d183f42281825228,0x2473c300028974c60004d20cc80004c8d8715e929e40000916062a55ba8cb30000099418082dcc9298c1a082dcc93465800026c5873c60004e4320b2474c60004dc319e00009918cbb552c64c00014ae98c0009a8633c00013ccab47b46580002695ce58200269718875d318001310c678000275db5244988a614a7000027987150b54e00004d2ee4f9448e956f01ecd716ba49a23d164a9447a2c9),
  (0x2d1a88a680c8887c24100a062332da71d9409,0x10000099184580004c8ca555088c0002b5268000279a4a97bb44000134c2db4efc99c00009d9c23c0002765b40889a7185a5934e30b500000512ac42dc4a8d0ec30cd31ef289328c8b7c6cc7c002519e482cc0802519e484a8000008e20441c65e8f48b873c60004de0bc000008de041005dd434017e4a3260000a250874c60004da0cc80004e8cc10011b40bac17744ef3152628c980002940000294000029973c300029974c60004d60cc80004d8cc10011ac0d2a0bba27798a931),
  (0x553d53a4299a3a8905fa182b851e7,0x240ffdaf4b2a0400052ae548416e0d310930da1e92e501bb3eef38230818f6488783f1999289c0a91558dca069e1111466e11a85b06002050426a8a408004988ee907a480000911806907a82cb8bc9481000926b4db3b24fa82c743fe98626212954),
  (0x481421526c2e2b331c6c8a4f242623198,0x2608004842eb6cf3c26108a216d8a84964810009317caf544cd940000144c81000911975f57c0748c5df0df91f33c4c5221148f3177ac3a61cd201354508b00009d1a24400049c2f89aa508b00009b10000136392200024a1916cf54480001230ce36d42324c950257665c88e7792a488e77934df074),
  (0x3a262f3f793b484b7b8a6a441e1b33528,0x13a71f6dbd5e211a953efd322b8ebe172bf2489abb30409b3e2294e115b3c6002952e329e57de48698d3dd647e975366274798aff7883c5e571a11c00024a150181e71423800048c2000048c3400001208272844c000299c000025e15b06002118116eaa1430000a26808004b42fd3cef61430000a5b5955726738321aa38321b000012508755273e4c360024617c8199a),
  (0x6c46224821291c49a378243c262419268,0x40000144c44002054054a9d6ba4cc100093184a73d39323c40ebd73c3000295c6b0e0e4c1e7e884a021e2121b33804d5111c4a00009285d1354800004f200002745cf180013a3280002461916cf53480001210d110008030183b6a1192e4a89b4334a00009519c35693a447900949576138cd3719d23888e7792),
  (0x593067d1aacae2e0b28520d00cb52bb1324c9,0x800020d4056c180083501000343a008000414c0220d428470000928541cf3000246813405b060020cc04780608351422b663001230ad80c0048c2e7ad86c0048b02b60300122c0800041880ad80c0048680acdb62992508e000121080001210b9e6000489020000489028b60c004178080001216022bd51326508ad98c004b8ad80c004b8b9eb61b00121c0ad80c0048702000014a000105a02b60300121202276ed1f029a1130000a2508748c00090a0612c0002545d3125d2cd5294e115b3c600296535b30600296535b3060029994dcf5b3360029974d6c36002418184d6cc60024c695892e966a991cf0c000a25d230002408184b000091196e0f919a5ca535b306002965373d6ccd800a574d6c360025f06135b3180096612ca181534c21196c060025d040000974138b6e93faf4e56c060025b04000096c1a05b749fd7a7339eb61b0012c82b6030012c82e0000103e02b6030012ec0c4e273cc00095c1000025704000092856c180081d011930e7ad86c004aa0ad80c004aa080001230800040d80ad80c004b7022d952a500002b6474cc00094c1982001210c6d003d9d3300025106d3b3509),
  (0x492233f4b4513156e5abf5cc1e7e7,0x1bff5f87665b018009316014b9a25c818009111d297349720600259a2973552da63309b9830012b2d76baa1374c03e9bc911e38fb41e7a4a38fb41e7a52326249bb383f9977c9bd811388cac664e2e6ecce3184a0029e3402573ca4bcd202a70069e525e69026e00000d0f802aa00b19cfdc18ca220),
  (0x7e65ae44678d997f18f367c615307,0x5200004f8a2cff1da8b50a4000026c70d42aa00400513480001322fb3fd75c29e8aa4c78dc67548dc676a252a964c40004d8ae52aa89a620002646558dd172384260000134987b5a9880009d75dad8267771d26191086c3292e78801d9a9),
  (0x232160191e1925241e286780c57566268,0x4da6089932112274aa594f00002940000299a13a58c147d0a73ff9301751aa56964c04d95e8978cd300495108682ea4a9000009f1000013b0b16247504a53100013a349c0400508e52c9527946674c000056d040004d8d002002999d30000154cf5daf3f32d3410001323400800a257aed7e102699c00009e653c0000a5b6d41f2639006f732),
  (0x222694b42639b04c7a1193904461108c6e389,0x14400006f206301631000012782b60300127820006ee040000942046529e000051290898000538f120b6030012683e0c1a535b306002956c01800a58456c31800a515b0060029456c01800a384000092c15b0060029a159c95a115b0c60028c56c01800a3140000249056c01800a586669154308000052ad80c0048e089fe3b0848b483d508ad86300144ad803001448ae5c09340f893e266316c060025e110106a94d800015b0000051200004b43113c1f69400009584523644992050c8698eb711c4c00004942b2e8a800009184cfc1d),
  (0x1373cd554c2a4f2b2e91903b17452c278,0x14a8525b00600289400034b8088244497d5b0e901a80a53a400a0294e914034a809d2005014e27336a81263a4500d26028c309447254a000014621ebed2d3320bf2827195004002959659613606986d886ac3a42869366c6fcce8001d90001d93a4500d0e0271db3e41494ba000724000724e914034280c330a334c3be4f107149352ef08d2ba808e914037f026823a0437e35d31904de35d3190),
  (0x3430942c303c3a0c100f0f5f904e26338,0x245cbb53e61ea698cc2dc21fe61173d6cf6002561173fc0009598cbec293ce61c5bc107b225d93a0b0ff923d8ba432896788a9517486512cf11a608f30a37151329c00009b18cf00004d8cba55b0030015b0001a840653c0000a5852299aef48a01a7c0661b160f9308d0035eca0dd7bf5d55b9),
  (0x8aa4f2326c3ad2615fb307522a587,0x90e900280a2537c1d1ebfb289066186f69a1d9aecf1339452460ea1cb5e4a9400002844e900280a11a2872d79361d2005014cac4698ed94793c1f39934f48014052a45176007a5398e90a01c28100036280a46234c5cca638f18cf7fa631eb323231961196c0600254689120e8972060024c4760ca9ff6497206002446f05a2e021f2),
  (0x989285eeee33303545475a433f6421628,0x2845cff0002421845cf5b3d80090865fa7e8cca4c5b0030015224312040025c4f2db338d469844810009513a400501523322080def3cca908b9f7c000ae61173e9e800498ca908b9e74df0a02b91dc0d18e80f732a422e7df0002a9845cfa7a0012232a422e79d37c280aa65b0269ee02dcbf604d3db89f98e04d3db38b915a0372997408d08b9fe0004960b2e270845cff00024906e529e000050890000048e0cd21d200280aa68b3963a4005015aa9646f48500e7c08001b7c052295dec841d54aa9400002993a400a0299a2a95),
  (0x3c93c54f019b3e6830171d4ce2e16b2123129,0x8000719013a4500d1900a30c141ac9528000050420f5e59f99b05d8a0deca5184dcf7e00056c2450000ad94e1173df80015b500400289669647fd54a472f18e842ffcd28c26e7fe000513092800051329c22e7fe0005128354e10f1529461373d6c3a7f6a0296125b0e951a80a594e1173d6c3a7f6a02956c3a406a029450c6bbb55b99b755059f2d2b8c414400de60001c1c04e9140341c02730504525c1404e91403414030bd7965864fa591fe5969a4030171dd4508b9fe00049c308b9eb67b001270c22e7f80012040caefd7a4800004942b603001250800012f8321b22e4a9000014b2a6000052c22e7f8001230c22e7ad9ec0048c308b9fe0004ba0ce58825c9),
  (0x535a605257595d72215b1d3c365fa1e68,0x538d98289fcf1d1cbebe285cf4aee734ae8ede24508564608edf8c22bc53578e01865d086f4b704d881a368896e9b4259498b481b5b789299eb0c6799065e08230429a922b71fad3a3eb850ac10c748a01a560100060c6004ac01601290079808000727013a4280727019817603e609cfc00087205d70820000086e0662000025e173f00021a8194ea4748500e3a02b600c00512800068e805c1221ee6b8d80ad87480d40529d2005014a748a01a36013a400a028a138cda7189),
  (0xc335198a7aebeabaf0ef9b2c6,0x4bbb69dc21a93265fd61a5fb9a9aa09ba6a84a0ed21d11030f014924c8fc8659952fc02494a93ab85a8723050464afe9b72324755dacc45285ad6c80b739a450cb4afeb8e223e89d0b9323431981b1c7fe488719a1c5764),
  (0x98b8d2c56c172760b8ac04aadb2c7,0x10000124b57361bb8ea46d7cb0c9c5ccaa60d11099804f0493ee3b83aeca1ebfdf3293a66734309e7f9a3e7181ec90e738434caa548e70869954c9d14288400438ba55e5a2c18e2944926c7eadb6ca7522fc031e5e990a08a6f464),
  (0x2f544529162a4c4f7b80815b823e403f8,0x247c260ecba950020029536ecd88beb3cc0006d60461b1f20c8c0a5d790534cea05b03d6ba74124000010c82b0b3e92138000042e0a917fe0b22910001250c82002150535d23abad525220002461624100109837753c38c5b948000048420000884182b31f2262c1846000047c2a32ff97efd7618c2230000ad800011d0a8cbfdbfe9cc46230e50693b06b928c83369cfbcfadd112b2db8b3d7cb1531),
  (0x955d226733e4435d3a9b0666e3c77,0x100007a415b66fa83a9520003ce0a6d33eb2b04398819e02f4919ca4364b4380c254723bb36c3000ff08bf36a031a65b0c003f42b0ed30920000fb0aabc2f1d92550ce0831d3416cb000f70c8b7f82450950007a8595fd21ee649679c6e554d2868fa397a64f338f63428c0007d144837cc24518000f63208b0a664),
  (0xbbbdfe37458d4089676880285e5525338,0x2749fc0008885d27ad9d80088864100088863a1399457d248f8600023c5f05b330011e3273e1d0008f19bba3968d7ca9000014b1a5000052ba4fe000468ba4f5b3b0011a320800468cedce27d336b9adc2a6b203344561d4666dc87fc3b31b6006002a9400035280c30eb3ba9f94c428c70e5ee231c28f28f49fc0008d7c300011ab51983f2bb8110c6581f0001f905e4001f9063aa8400008a4108204001f70571d544000089c1000025e110810007d418eaa58c2cc464d400001448000050899b52713a540400002990ec49b49990c1dfa897ac14ec49afd9),
  (0xb32474709a44859c24212919262e9c6a8,0x7c16ccc004620ad818008c415b0c003e903230d8afe4911a006719f8600022d0400011682b51a002b999605b030011582f2000f8c0c87509f0c0004520be0b666002290604001f08190ea2a22100089c14c87528c9f0f00013638f84b200112833b14c7500000991a464f87c000513108004460cb69d09324d422233586a521246929b120cd29e0d25486586125ebb466f47a67c30001150be0b6660022a18100079a0475d942000044c2b60600226191dc3648),
  (0x130a4341a0f098521c169e0fd107a45930569,0x4c30c92224950f73085998589423526e892ea4dd27e843c5128795633cccd3bcb405c80b8ef2d020000fdc0ad86001fb8196af59c948230483a0790007ea05721f266c7a611080001110be1800089c17c300011d82f82d998008ec1810007e60476973b7686c0188800011e20000894100004720ad818008e41790007e2063b811c140c0501c4800011a2f8600022305f0c00046e0be0b666002370604001f781936e7573dfcb3b848ad801800ad8000da60281f1f77d40ff928bcec648740f81ded9376c9bbd1),
  (0x18550bb8ff522152856194c8cd1e7,0x2b82180e14840c7a884000009384c7a96000009f161ce0736a00000a2400004e880000508bb14c9126338e5633279e48925d8ce3954cc5e791c4a75412a2d0661416691eb54be0952b54be098cfeda2639fdb4),
  (0x514d0a442a49bf5450c1d5e910a97,0x90871828faa5844c00029972b14f99317c0e492319d878998bdd4d4930c67554e662cea5304002493d817da5c4a9bb846629aa2744d52c916cf544c736d42324c94fdc966111c4824f8da059619),
  (0x5c9f8c3bfcd5ab6accbb1c998ca37,0x51a582d97ad32c92cde9225b060021d0480000242104b37a49000009e454a5470ca6b64c004320c3943245da94d27040027660400276aca186a3ef99f87087a6c93e391d91d4aa3c659e3c5b73298ba2604c4e6f072c4e000004b42b2844c00028940000256120dbaa1430000a5a020012909f4f3bd94190d3958a8f09),
  (0x26235dc6b6d53035c34b597266352b348,0x4f8f49362548f4936265b060020e81e220f0616251000041b02b6030012a2b6030012782b6030012d0ad59abb124b60c00419020000498a00001268200004ac26bd1a556505c0ad80c004888000052ad80c004960ad80c004a42676ec438e99b311fe48052a9717766aa51cca8b9bb890015040c9737312002a081000025562fd6f59b7996c06002430569481d12d830010340905d0993e64800004f2b6030012f09bf4ffb194a9ad930010240a25306e2fe3b992385a67bc008c3ab84183a49fc3a39da2372),
  (0x1e94681e25236c425e2e21346a453f198,0x35b522c99c00009b19ad9060026c66040026c75b52209a420004820ae40c0049103aa5495a307ea75b944b93277287926908001290ae40c004890346a552c000024e15b8c17a80000289000024a1758c27267910f8785599c46c549422c2e96b113ccb6018009e7172060025d06ce292e606002691d8c05ab9818009da58c05b0d34b4),
  (0x148985c191109c6033141a9687f6d539989b9,0x15fdf5813533bf41ced945dd9d3a05d3307550845fc59222e20402324c3aa08aaa292e5d82b93b4f993fd25e64087807c000e7a02bb9acf8fa7c82000080d015b0600203405f00039d80d88c4116158cc427816c060024f817c0288c4116158cc4508b00009d1a24200049a0a82e40c0049d02102f458d97f465c1a89422c00026c400004d8c8400092c100001330ad8060026615c818009360400004fc3ad3c61c946d09571426c00026465b0030015a9302001310e53446c1cf90e65a72c8ce980000ada010009f15f8c79d26fa10a0677b1),
  (0x444b484b0b177f61d68e262919309c2a8,0x243357b6293bbbaa8a94348cce34a1b1b1b8c82b48d7fcdf4248712f7ae3e0d44016d5491ac1682ec27c1aef00046c2f835cb67e0023618bc4c000023215b03001190aa9529c00009918cf00004c8be0d7780022e17c1ae5b3f001170a87bdaf835cb67e0022a15b03001150c8c162c8a2611a0c74d9598d0639eccb81cd24226a12ab24a337c1aebe000a500000a59040022c5c7e5e1e665f7e9fb532),
  (0x302124393d24483f55872533192130308,0x95111fa84299843622c907ffcd32cc00004b2c3760d200002490f4bc4245ff2ce93341eb66c00428ae74514600020c58f7e8d283d6cd800811450d914251800086653845cf5b3f600295468b92d6670d4ece64e18162d8d51e679dd413900749091c8dc5a11489f481d2e82e4),
  (0x80576761b1404e4b4c442b5c436167308,0x4e7e00040c2e7ad9b001030da00456c8501000808577370240f9c89cf8e800438c9d1fe2bf52808924040021453dd126325c1a62a4000052ca9800014ae7c740020c66a03190bb052198ca7afaa009912b514944e7c26a820d9a7ce28e078350fc3c0f9ea465206e0a5434dd568a46381cfc00085c15f820000814158400010182e0e7e0004260ac5180008041e16ea14a300010f0800009d121c552d4000014c80001210a405a01e4997111fa85859),
  (0x642c5a8b9ad2216a572d8d0b6361c94cdc449,0x200008785cfc00084c173d6cd80084c173f000214811b8d4f4200008684000211056c18008441000084e0553b738191000042c2e7e00041e0b9eb66c0041e0b9f80010940a7c16079b494674000142284420002121508080041a0ad64ae40c65f28c272f0000a661250000a64000029650001070c24a0001430c24b628c0050c32100082c11ca728642d1cc468ce80002894808004120aa241d2179c88a309cbc0002961250000a59080040e0b820751849e586324a00020219cd547961b4a96020010182b1882eae6bcc8f268919877952000029672cb41bd0e0d11ab82071434c88a877ee3928468634840021215cd54801754a100010b01000838563105e338b99416c18008286eea0),
  (0x54ad82e6d72a3a5ed59a660d59b07,0x9c18929c922c0fac797b24e932e031c6952265c0638d310f204b749d524e78c0009e5c70c99aabdb940000269142f99c4ea5088dd0be73a433c231b9fece9c79281c329051a8e548c329051a8e61524532c89d2bacbf01a49cf55f1b00d794d6214812ca79820a82b01760),
  (0x98cd32e3d1a1d254a4ca556ad7197,0x39e0c000ad947e9ea2654f02be9a897ccb0d993c64d9650aba5d4d43c3a5139e6000498b8ecbfa48000048888283392a573cc00096443d5366666576324432a35d8c910cc27e9a28176bce494ddd8b9aaca17653934b4ac83cab1ea73274d50),
  (0x4f7844474450111533844b7048291e258,0x2421866aed0c7a81355152b9e180014cb1320ba615da2453b8c6b4810ec7f76ef7116e5e241704bee9b918d69021d8fede78e2626ef57986883fbeaab196b05102c2000045e0c81c508b00009b1600000938400020681148a4909b00009917576dfaa573c300029613600013cd2bb6fda136000134d82abb9245955cfa6cd27a58e96386aee92),
  (0x60a502a56ff94690bea305c858307,0x5197f03c3494dc071a8bca6acb870924f862627b29dfe6de85d2ed2456a7e65ff8c65b030011e3c2e0300100832241d09710c004688e4483a25c4300116331a2649249cc361b3194a7800014b2b7695e7394c7bc270d21e94cc12696bff3176508909dcdb1221d489f4a879288e4),
  (0x8b8e824489a93532995a9287e5487,0x10848080094857671488000013e32020024e1b180b522d8300102409b6a3912e4a8cc83224a8ca4b346c46aa094b60c0040102655d682332622ff798d369ae71ba51b1196325434ababbf66e0ab4705d303a51303470d29a0000991447c495929a00009e692a86e1d9),
  (0xb11d24297c247339924a054a68e87,0x800004f200010b4088365aa010009a68da4cf313600a7d033465800026c5809aa4919e00009918c82b5aa58c9800029633c00013cd2415ada33c000134c89398128cb00004ec272e00013ae55dcc63365565e9000009a6410008b13d0cbf7253800013ac72533f8d9ac7123249163c6104ca5655d17eb32e030010440c416200d0800011783600006b4401110068),
  (0x2fa87b2f5e2f5c9d514f3d9c7f2024388,0x486e9f30dc69a256c0c004760800040580800009986818ae62daa9b9818009886700008d206951d8296b320999c48714a325b18600294504f83beb398b1d203335e5730300132348badead6da23460001178315b2300117831080045e0c6a95792a410008b415c8f636e8cc8200115832d837a466998000045209844e40000264632c0001322000089c1000013109b7573c180015b000009f1000086a045004d853a0ac9104b5b419800011f0906954),
  (0x2319194d4e262e5f77d8dea1f29990468,0x285c9eb44cd892a29c336939e1800144a086cc912ea0600052babb1886766386bbb2b251aa15ef3da65b0600207c04f80e200ab504680b80c0040e80fa02ec9a8fde6908000112c0ad818008960570180081b01000047b036734ba6d4c888800011e40ad8060026104200003636008000435808cfe1272519e31245b00600289884002238190944d79d4feb31a145193000052c64b630c0052c820011140c64c0001470c6b94e10fa7c043db8c9208004430319300005142ba85e857f727818a962100088204000028619834e24669fd81462226dbab50811e8a2),
  (0x3c3a3130376110125c9f4a294d2935268,0x972d3997756dc229247a9cbf3b30c65b9b812bc2911d96e919b9c9290bfa1c13488ae218008d1a7ccdc71f6010631d61282c5400001230800043c2e14aa4000026c5cf180013620000484200010d087c5dae7830002b641364182625d77f12b331000134d48ebbf7e5991cfafadb4c00004b2354ad251727ad12),
  (0x4909cb3471a56350794a448661997,0xd2aed95d9885b018009110c4a29020012caeb129481000926b12972d42804ce7980012b0d8049513a460004a4260ba92a4e9180012708000098868a92a9f190d461d169a2726498b4c7c9224c3354b22429619b3168ffaa400009d45a6d9b934d48f4),
  (0x463a373f446dbf7fdb63914f971923268,0xa2673b12566f376445c57cbe9be868319ab4c81d220444d90bf18bb81070c65b0300111408a05c273cc00094864020000084a0563139e600049c2000049c200004bc2b6030012f0800042302324748c000928489020012d0882ec618d52ba4600048c2000014cad8030014cc810009584000029c6db52209916c01800a26408004a436c9529e000052ca6b660c0052cc10009386d4cad92608004942bd12404254ae91800126320400246100000a66cabb660662f8bb4374e4e6264e891fd92),
  (0xb3976a1486532428790a66650f257,0x2600000908400009584d22939e1800144a00001290881f7aea0600052d0080093847a6cdca4c1e91f848412af3e661a64e90eb93b6490951c26acc5354499a41e9088d2c929bb1c92e647a3e87787d9cc0f94519a3a696488d2512),
  (0x262e262b2a1f2135752f3f799f30351f8,0x56735c6e64dd7561927d4cbd315ea492a63694a8ca88c6d295198f0942d14c4f9a2490891c35b735952ca7800014a000014cd0b0d6dcd6643c4faaa769498b850e145d8479900003c36008000122321c244a98a952ca7800014a0001e19004000096681c244a98a986c0fcd09b728f58d33462b08c61a1138),
  (0x120d8422b1489c9ed4839e86a39308dc74999,0x5825ec0ccc00008912d606907b7bd92a35ff3ec4b36f0efa96699f0343bda1000022e81f098043bda21073c60004dc2e00001e4300400021040400009441587f8108192000013e2e78c0009a8400004d420001e41007000020fc04000093c1157701122973c180015b000009d15d8eb609734729e74d00cd171191d66d07540f3952b9e180014b4a9b41d503ce6aef3d1ea5e61138bcadff442a863000078cc01000083101000024104421c7b38a4),
  (0x338f69672313224921293d80205a2e298,0x2f3f732121d799cf1800132242d80600266130000086d01193a630002795cc0c004c423d64ae98c0009a573030013e36ab35a7d720bf264c4a491b0b7b54b193000052d2c2dedac4a2d092dcabbb1066000045c3c389f29000022a1000013a2e78c0009d13052f50a74019339e0c000ad4ca48258534cbad0ee83f153286b522c69),
  (0x914020241718252a17182918257353438,0x11a30000508b9e0c000ada900008a9015fc158d18000299bd1a3d95655849510690299a762d55a947b4f5b51849944690403666045542764ecf3fd33d1665c6252c9057f3256c0c0046208000051330c52a10e66d818008bc135c48a0ad4c00002691776db732),
  (0x758229a5273c292e2779224a482593af8,0x2323000056d8b6006002b939a0d01339e0c000aa5cf5b01b00154b752681ecb8df84069a6323000056c8e7830002ac5cf180013a2b499d5c131ba958ce663081913a4f13e654641893552c1190622794ce9cce7b4980003d3e00b0b6018009b1880a5b5a48b84b6b54ab600c0052d1096d6d302001348f902bf09249e9d586673c60004ec3600001e95004000202601380e51930000518b000008ab013000034310020000265046),
  (0x148784226158b8a83330198f4d06952d40d89,0x51a3f0021661f0c0e89e33ec92470d860c654e4143fc9655287ea836698001831400463001b6500b02003ded3d010000ebf802c1005815bc0c810000ebe8027a00b3a94d0cb905b8108001d7b006a805e67529a19721000023a815b030011d40c200075e401000046980e33a94d0cb9139e30002761b00000f5c80250000040dc02580b3425ef7fc0c224e78c0009c8400004e420001eb700400004c60ad8060026304000206a010000132408a804b28053e0628c8c00015b230a0000026e159bb67b0f733e88519cf06000548b9eb6036002a45cf0600054c32445cfe12f5295bb71),
  (0x3a35804a30331a151a1c3d3e4c33202a8,0x13762d8dfcbe408c0001ec465c1426b96c3a7d403c8ad86001e45475e19225bcc003f29cf37a0649b3546ad22523dc62007336732f7ca045f2825c3e508421f288000097120ef65a400002792f4c1625f48400056c209592c32c34c1e09f38e6306a40923f1f8010b2),
  (0x170844c2e27a5cd91161c59fc9f2f1c880459,0xf9027588994cafe8789217e5d8a327c813adaa4a65b0c003ca094065b5a04d72d874fa8078c16b8e9c500f1827e5bdcb20a8705bcc003c20add8abac1639080001162f835c74f8a022a17c1ae5b0e9fd404542d72e074fa807f847162aeb058e440000891000044c2b6060022615bcc003f42e870e15e8b044800011cbe0d71d3e2808885f06b96c3a7f501110b5cb81d3ea01f616e2f9ed901cd98be0d72d874fea023c56c0c00478b5c74e2807c840003e4330d96cc6e48c27d51f835c74f8a0234400011a2b2dc3a721d1b5e20e32de6001ea170cef341bc8884d72e074fa807985a19de683791112de68a371fd3f1892e4d45a1bfa8a84a2),
  (0x56910a6529919e4ca4a2488c94a67,0x2461c14878908d0646ecc209afa4a2d9d1e3595025611af4cc304d7b254304d7b261dcd97498e23276493a347caa333405150b7b8669000009b1c509449253232827f516c8a1e9bf2da617e525e32),
  (0x2421241926231825233a202f384e863e8,0x24952d1e66311a332420a403ab31d9334911f160e4a91f160e4dea03a47e235ae4a8e235ae4c0001f704eb2f412e3597a1781a27904b22707b67afba9792c60416e8878af829a22a240000284600000a717040d85d78500c5596c9df17593351),
  (0x56a532e1445dbb5320f1e469aecd7,0x12ddccf236c95b5b0e93532b98dc5d92d592efd84d34c42072c6000004f88b4540000144cac914d5c6cd1bf0ccb60c004020b03f9cd1a4be8134dbf33d4a5b368c9a8305c27520000136200002621c9163755270100144d25b4ff49),
  (0x9a484720244243823f231d29212949998,0x844600015b08ad831800ad8880041303094d0b648880041102b935e768080040f02ed11404c27d5b6487a052f6cc4400204815c9aefb210000101c0c1202a961130000a500000a6400020281a240590000201814aafb49d4d17626402ebb4fcd608a6d9804976091e4048c1a6645b0060028922289d5089800052c22b618c0052c22600014cc1d2a2d),
  (0x72476547304044494c1b6ba7195746708,0x12e80300144cb34943670e19ef8b8e940901130fb3d2991800009264ac8679b0f6b46b711631eeb190c178ab91ae49d8e5e9c88f77b3ac0ceed4c4addc7ade96b4c0ae29c47958a269dc52ac8c54479589684af1bfc8c5c05c080003ca80be01d22806d90159c1000079301000083a056c180083a04e914036b809c2881731000012782b6030012783325b00600282110080e916c00c0055344040020a818bc75),
  (0x2b5ef2b5254fa6553d5ba36b76d77,0x2908a13e0d71d3e2808b845983a27c1ae3a7c501150b9a50d2486efa66036546be9980d9abfa848b6a9e8a1b1ceac924b8f198532a4000052c3db76eb8ad35e93c7533491eccb2db18191183169a170baec17648800009515b01800951b03eccab24b600c005338f84bb20ed2),
  (0x35222765303a5fba4871663035212b298,0x1b7df24dae804697447490850d8151913e0d71d3e2808e5ac46fcbca48676611a2f723a7aa14bc7df84650f07c1ae3a7c5011682bb84000089856c0c0044c200008e85f06b8e9f1404560d9851311080044432bc066946580002646410008f18e86c9c12800004f310800468ac94dd24664dbb4b0967a759862058d76235c3c4d249770d5a80654cc356a019),
  (0x2926241a2c2b3385bf424b70262419268,0x78d9cbb1598f6069624acaac70d6611e568975fe060c648f38eaec7a47d31022da5ee650840007ca05f06b8e9f14047c2bae4a1000022615b03001130c20003e302f835c74f8a023a1ae4a25b00c004d8b11c949173030013231d0e9f54b193000052ae60600279a6874fb3a44a5f4958fde484cc1a80d2656a2a612),
  (0xd6390d62b391e084a2231a490fd7ea5102be9,0x800011a2f835c74f8a022e17c1ae5b0e9fd4045c308000f2602f835c74f8a0226817c1ae3a7c5011782f835c74f8a023c815823b992f835c74f8a022d04000112c0ad801800ad8e914035ac038831a09e319f835c74f8a023a8185930ac61d30b261589da68c0002298840023c66ec98562c298a00023462b6260023456c985646e9985b0300116361d427c1ae3a7c501122f835cb61d3fa80891b1dc5848a210008e5763b8b0927c1ae91d3f2808a57b0a0c5f651080046cd646790c33420003fd02f835c74f8a023705f06b8e9f1404642f835c74f8a0231817e7550b8840007f605f06b8e9f14046a0be0d71d3e2808b85f06b8e9f140461039d54400004a8800022a100004660800022f81aeaa4f835c74f8a022e81000045d03821d56be0d71d3e2808bc1000044420006a780600000a24c90e289),
  (0x100a8501f169d8b835180d456341d25783349,0x15052cb253a8fc3720cd6da16f994cc11ece8a80ffc899b24f8940005338000026c45fd6f581a5f428000a2685a60f3dbc1f364d2698812a1185894aa0657214269b3998f08cc24331a5a49b6815f34a3f25cb2ea95c44dc4630d07b8e9c500f3203502607e02ee62041321000022217c1ae3a7c5011b0be0d72d874fea0236184000797017c1ae3a7c5011440be0d71d3e2808cc17c1ae3a7c5011f40a3736fabda7c8800011e200008c856c0c004642f71d38a01e540400011882000089e0400011ec0ab9b7d5ed3e4),
  (0x396289e46661923a9521981096187,0x170e1199100000274400004d432f553632d801800aa5154d5d56d46d252ada8944ca3086a90000275d2bba1c4dd4292b8c1da94ae512c4a9575f2acc44a6529a00009e6323066a9a00009a65ca25099d72aef6099ae30f4),
  (0x158bcaebd7158510a52e9754e8f4527cb41a9,0x4837d2090b23c4efc1bd7d33e340004ac360180b656a27c680009484000094840000902056c060024081788400493e25000144a3e5400049c34182d803001430c8100097c19cbf40bd994a6f8f400052ca7800014af9d0001250ca78000146329e0000504329ad983001410cc1000974195bb3a6fc6a647ce8000918653c0000a118ddb3e7d794a95f2a000242100000a66408004b20ccbfa81bda733a4fb00025c570424653c72a200012a28943e48d5e6608cf94780009319200012638b600c0053336cf698c529f3a00024469094f44002897cc63892fa073f3a000259a4253d1000a596620a8be1e08cf95000124c900009341902001268336cf4f1f529820012582b98c7122a66e671c068),
  (0xb0252b2f2c1940482426262e3e45421e8,0x1f11400056c00008f6056c00c005738000048a08a9abb2e5b511899824a8a583334cf36d4142674c95147e66e352a9000023781c1182f55002002899e9b5fa939f737c5b34dc46bb894e347d83b2bb65342b4d4cb6018009e704e292e606002691e7c4bab9818009dd720ad267bbde34),
  (0x636d796f2f492e2b2e1a3d262e47348f8,0x800009185f1a00024619bd9693e2500014ce00001290884a7792f88a0002b67d0a000289666cf1dfecf51e580014a000014aaba74275a9b1eefce6aa6500000512edb322ad6918133fc7a0e67b66c2c2292c099f7992f34b44b4400004b230efd89211f90c3b23d9d3d1815a600037cc02b010e7f45c682f5503f924000027456c030013a200002761d8e2fef32),
  (0x6b50ac7c4d762e8e412a4433262946218,0x2000045d80ad80c004bc3e1b01c5c582e40c004b42bd40a4000027456c030013a2000027215c8180095874606d48b6006002a99810009b1229ada8ec4d008004c88fc952e5166a010009e674c0000552bf254adbd95cc1569c2ba6700002766b6418009d9810009dd2549fad9972060025c76af5a593911b5025000005132347db4b2bf76ab8f765e678e9496b216529da3f4ce4c00089f01da19e9283e1f28),
  (0x502449519978303519267129442c2b2e8,0x2840007b980529e566c49b16296f2650000046b80e814d514900009185856b699724a4800048420000264672600046980ec74a3d99420003da403000012e23976b52b8d4cf199a9b45bc8b31f3f4d9e446d8fee927445f4c9420003d7c0300001248e4abaa2f65dfeec4c453420003d6c031f8ed12abff823cc90e720d3b34a7200f782ba9),
  (0x354f7238212421293353976e212921298,0x800009141726a59202002430581e81d5aa2640400482080000508cd6cf5a263d404493481d662f4d14251d7fdf4b357a353924e9269526cc000049429014b187c4a00029c781025f53e8500014a3440000a11a40000512fd2407727e850001463480000a5d20024f1983d3dbc925baffe44668f43de24ab24d1f299),
  (0x2152535c331e52b3fa4f2e52854c55368,0x16c66092496c01800a250e1b0878cae8030014a3f2cd262434ce7b000222a017c254c8a690f5aee2f6df79b60892a250000025904a07bd48f4800004cc2f8a80009984000095c10000131826f4987253a600002b6c7c4500015e2c700000885804000092204000090b0117fcaf2acd3400013e3a76bc58f29d9af600f34e674c000056d676b0c27299c84000d3a8020000489026876a35c7bcc000026e133b583c5b4c8080092419426bb3809e6753276b05cd29),
  (0x77512e7054552b2e9781669b4c2c291f8,0x16c00c0056d08000fd300ac951bf167e228000ad85dacc368d27199364653ccf9500012a32040024507db4e4924908000fcb00dc74a4a19500200295717698d7123e61cd853cea917f37deb6d733930002256017ca800095940007e18063433d2a0000112900c82d80c004a42a4017051490000931902001270abe441a52400024467260004494032040024a1788bfb128000096516b2546f89982ed661d169176b3059d4cbcfd8e8),
  (0x1d141c78a7d4ad58b4319cc7c3c1f2d920eb9,0x40001fe601bdd4100007f88056402c583a13e3400049e0b83c000008ab804700e91403592009d015c02cc46229227c680009341000024a1000024d04000115500800012140ad80c0048502748a01ac7004000091b010000255404599c49d649f2a00024b064800048c28b600c00512000026906408004830337aaef898b4be740004920cd0000908653c0000a594d6cc1800a59c000099c19820012040ca315dd6a1dbcc93400025c67000026506608004be0ae26b3a72d8b952be5400048a0c900009519020012e82f7056faffbd08d93800013083edaa74fd7bc22a53a3306002895f92445c381e7863b397d517c692a28ca0b4a1cc14f73128ffc215277e00a33e340004a432000008a0806205b01800944133b1eb5644f950001270b0a12040024f057d91097ead24f950001250800009915b00c004c88000099864080049a0bee6655dc8f2),
  (0x4444723d8988486f48543a3e484850228,0x10dc65b46f3c15ca892a28101d6ad3969c5b1c000fb0b1ba273680c58c6bc48dc07d6ad4a0b04426c70003dc3108004689e3be6e4439123113638001ea18840022c679af8f98642a28922ad1d27c5d60a89c54a00008e605d1e376651ef07024635e1df5d95c1d87488f56840f896b8cb6a577469f1e248213e3109a4551b740aa8a2244b68af87933c4c71215c2cc3aede6a40488617373c653cab589c2c6f5003ec0),
  (0x8089bc2e5a2e4139672f492e2f5d30408,0x26c4e9c500ff82b88600234472b12d0926cb0003fa0ae47486a022c72770be2e76536274e2807ec15c4300112348c8e9e0280a265da4a7dbd332209e2635ccb91d21a808a6f03f0670a4b193652531cc0001f306c184f942000046422906d100007bc110000045c229879892c63a3f1f2d940000144bb2078bbda55d420c647f9915a56f07da5f06b878002955a9536674798d27247f30f25cb757d142871c31),
  (0x62303c3a272c64653a6c9692bd6751358,0x9470000911a457518a49f84469b2dd2d8cf921caea30c6abd88a915d4618d57b11ad3b51ed91083a0fa63493e6d778002395e87b8beff4e5f36bbc00114dadf7c98240c116fb8878776998463a41403cd02b606002361b048c20000f2c0ad87486a023213a405011909cc7a88e90500f240ad818008b840001170b03380d20000f1c0ad87486a022a13a40501150800009910e4d9025f06b96c0fc005532dbd593a366d801800ad94ae7b312d2e0acd80641911),
  (0x3f77b0dc6e689543372e2aa3673349588,0x124000008cc1b30a2940001238260f835de0008c41b30a4d71d38a01fd813a41403fb028748a01b490058499856bb0003f9020001fc813a400a0294000da380274801405089ca6016cd760007ee04000da280274b44b5d20a01fa818000028919f54a93f06bbc0011382000089c100000a50f403c2598000d9f80272b3b35b3d00633ea6f265a55340f2a988e252d58d28c9f06bbf0004f3193e0d77e0009d18dc46a321940000269000013632ed3c566293cc658025ab734a380004a8c8ed9324a51c00024c4738c49c88d2),
  (0x6195922ed8f15192544015c745021288b4459,0x3e0d77800229810000453020006f9e0043724497fb4b7bd38edac0139822af2ee0de0633e0d7780023617c1ae5b3f0011b0dc3b96249ae3a71403cc809d20a01e64056c01800a250e914036ce008824b0ee5896bb0003cb808000797015b0e901a80a53a400a0294000db280274801405389c9d67535b30001b63005189fd19e165ae3a71403c9809d20a01e4c040000294000028c4655631b1a990000daf80260e19bced2da600078f01a0080052b34b795d8cd398000def400870817c731e47ad1e79bf72888c0006d5c01397f466ed96d54018caac63505319c9f06b9fc0015b3698001e1406365bcaebe8bced30003c180ec77086202f33e0d77800235059b0),
  (0x4ea10bc912d960aa573f8d9aea69840562619,0x9aec000f7e020001efc04000dc6802c0ba753c94b6006002b5b3c000f7a039477abc6c4ccda60007bb015c4b0e1789d3ae3a71403dc809d20a01ee404669f34a02f9da60007b7019c4af72288d33678001ed4051a85fd4065b3c000f66034ca17f501998803a41403d880da9568135d8001ebc05ae3a71403d780da956826821017552ad09f06bbc0011582f835cb67e0022b05f06bbc00117c0c75178b4d917000008a415b03001148200008ba0579097b1427253800013a319e00009d17c1aef00044e0be0d72d9f80089c17c1aef00045b02b44839b352c116b8e9c500f4a027482807a5015b0030015b1d22806dcc012123040ea2e5547cc75d8001e8c040003d1808001b71006615394bda13d8230001b6f004c103a8b9550c31),
  (0x2112d10522a9605c180fd1080721489846939,0xa30001ef05f56dfd22230001ed06c2e02c942450000ad9ae3a71403ed80a08fd01a0cc1d8001e905db6af7ae53aec000fae022db4fad4e99aec000faa02c384e51eb26d96657722a65a3a52614147d460f935c7e000ad7c4500015b193e0d71f8002b66b8e9c500f9a027482807cd014000013a229cffe4ee640188825a6fecce980000ad8000dcb80220960ceb2cb0480ad998f9ec0c64a99ec0c64cd760007c1010000f82020006e3c01391def4),
  (0x239ec3c431b89032237dcd6a02e3e0cc603a9,0x14c08004c439427c22a9810009f100000a24000028c5eab669b90fd130001bc7004e5f06eb78a00c67f720487ab0428cc1da7ea626c2724d183e4d77e0009885f150001310c64f835df800262110f0000340f80086b3f4a307c9ae7e000a65f128000a66327c1ae7e000a672307cdaefc0013e2f9a80009f14fac058599460f935cfc00144be25000144c64f835cfc0014480000513183e6d77e0009d17cd40004e8cf7ee30da548cb90d846373366f54001322800002645eb6e38baa4df6b664e20ee6196f96e0ebc979ea50385b9511),
  (0x814b11c292a8a4526039060a2470f1203c419,0x460f935cfc0014e2f894000538c64f835cfc0014e2000014e200002710639f85b3a2d874e06a02b68c1f26b8fc0015cbe228000ae6327c1ae3f0005738000684d0010a60c29335c74e28078d804e90500f1b00882157b6cea29af90aa648c0007ce067203baa0b32df5c653297405d45a54d092800050c260000026304f5909140002ac58e000004cf02194b2a01dbaec000f0b009cd3bf4898e90500f090089ff7ba9e5a04d2760007aa06967e46ca6f53930a2800052cf4fb9d),
  (0x831e5238511dc2e3d0f5474530bcce134520a8f6a,0x28c1f26b8e9fc5013a2f89d2a0a02746327c1ae3a7f1404e89d200a02745aec000f3f00800079f8056c3a40d404f4274802809e84000d034009d200a027f8139592a307c9aefc001362f8a80009b18c9f06bbf0004d8800009b16b8e9c500f3d009d20a01e7a015b00c004ec2000027613a4500d02c00c000027e8119b4fb36674e28079d8057303001390a2de7f66e4dcc0c004dc33bd6d88266d801800ad97303001350e7ab3632c8f4b0669335335d8001e66010000f3300ad87481a809884e9005013108001a0080189382910d760007988040003cc402b61d206a027c4e9005013e20006ffc0127ebda848a00015b35c74e280797804e90500f2f00ad80600274400004e8800009de0467f9c24cb6006002b64af57ee6191b4af4a337d335c74e280794804e90500f2900ad80600279000013c8bafc3095b0030015b1baf6de166e806002759e3a5106729aa04c033e528c1f26b9f80028217c4a00028218c9f06b9f80028211000001398293812ba),
  (0x3e9e4c8713b9e0f216131996e304e20d2d929,0x546ddc57dbc3caf7195e7d2b932db985b2fe8a0ce0974e5eeb013f023715430f7dd7158aa577478e55d561140617f431825ba0d1f1d881b3784a6da91c1c3205b042fbc3dcb87788506ee2bede1e579f9f0d906e4577cc29b6fd1b067be07499c39a1dd886ea194b0029c200160081b000001937c0043e8003bc020003419002000c9ba002748a01a0c801000343d800bc0464024801ee040001e5c05aec000f4700b5c74e2807a38051b040001e54040003d14027482807a28057080003c980b5d8001e86016b8e9c500f4300ae28c1f26bbf0004f8be2a00027c6327c1aefc0013e3c35c74e2807a0804e90500f4100ad8060027e1f03a4500d03c00810091c),
  (0x4cc17154e896b160f21b6bb675407,0x14c364785952d5c8619714ecdffa02d8732d9408fbddd824137bbb0484c0a0b687b221c644efc5f494dccd109ebe545598e8d363b622f78721ace1f1ad546e1c49cadb19489ae18002545a728e9728af248000049889be1377b0088a95ae1800244439c9edf1688e319136396413db7a62),
  (0x3c3a1711101c418626522e2126331f218,0x1325774ddbb0d444e48956f587c998c302c087304ab846166144c00007d85a780cd200001322d7060009910000f909766f01283d613f366323000056ca57b53a6a952f74f85fae6387838490a468805937c76e81af7b98f6d56d15c73ae24),
  (0x4a90a1e32ff2215c50f19514d0a47,0x124d47edc9307fc3499b82509bdaada276ab69200002245a16ab6a95ae06000a5000047340b55b608e28d24db294eb4ef4c1b284de8fed13a3fb49088351fdaa594f000029984b5bb71338876a1272544b019),
  (0x45471f3d37298a4e26236b21242124198,0x41e663f17498f80dc54623618ef19e76ec8c103c070a300008f84724945180004743249490850499256b8180029400002996b8180028614aa153b235c0c001410a529ded529ab7fd1321054e0eb5c0c0014ad7030005326a3f8c4c4fc6c448c34e6616627d5f32421a6c793315365a),
  (0x52650ae41221d45d8972a64652ab7,0x1a60dff39a6b9c6e9088cb192868f23b551a6307056a26b860009085a75aad24000025c44034d8952b5c30004a888503460cd88adc50ed6529b5d8c00144d4776337b7b4bc60f1b7a0f359f2622c2927c609e8a6c7307bbe8a05bdf5925376e25a6b2),
  (0x3a4a303a33122682962e51291943292b8,0x3571a6c9eede08c00004889c3f3ca4ac921dab7e7d5a524c3000b79fe5cd22976000e479bc0e2a1c1b6894800004d8b5c180026c400004d4363046a116b86c0015b0000235040000948505b51e096cbb59e8aaa75c18002699c24a8e65b22ed6761ce9aed8fa400004b8a088e4e924576396e4ccb18eca2db2),
  (0x3b4746e331c8f8827130a1842291c8a8a2269,0x142580004a8ce580008ca074477b49460f9d25f8000ad8c1f49cbf00015b39600023181844600015b000023181c2049521d966446776b6de4b4c463340e3ba7990c1176b6dda34c8209c5dadb75f533e180008b20641289f0c0004570200008ae05850104a4800004ac200002645a1f05ea95ae06000a500002521000013cd03e0bd838ecd490d3d5814866000024611076692363adb00952b5c0c0014b48eb6c02696fc31132),
  (0xad623d5df6285d1e4c720225f4c67,0x1343e0cd4b6328d8d3a668b8b5b81f56a839624589f8cc5ecbe8dcccd72a44b1f278e9369ce18bac9b140000144c8ca40d7b441853285d15c7b1eb3ec239fe21cdef1a44b0937f002b1f403a255c7cfdeda8e3d853773e10de008fe013c04bc0256047b82ac0b8508e0001210883c00001ea4056284b00009713ee05f4),
  (0x1e4420eca12098584b258cc281e1919d28309,0x4f8e00022a1924a507ba538b1bfe00142307ba728b1bfe001422f831a36001422c681800508a34453cd41ee94e3f80014cc1ee9ca3f80014cbe0300014c80000532c68180052b0d3afd09a0f74a71fc000a260f74e51fc000a25f018000a250661959c48428d7c866638657d92a551a2ac5199f0c000472f70caf1253e180008a5c68ab0a6596ecbae1913cd39a843acb0d15127065a3732493845cff8001362b84e1f7b52a4000052ca9800014a000026466ac611e182996cce2bf9a72),
  (0x669d8334ec172044b1ce16ee9e427,0xa71e293ede2e629a44cc324fb86baf98692a65cd7edd6799a6910fcc93f6460a226a4b2ec23363dcc3acaa685636af091188e6aebd4924755cc0fee372a58c980002969957303fb8dcdadcc0803c84227248cead10680c67c30001190c80c27c700011708e4928),
  (0x967021242135313f34866b29262921268,0x13e03000144a31a060014224000023d044554d7d060002959403000a651e6d67c4ce1b3724845322d46630d9922524cf3050ff51995343f517754cf8e000221074aa8a8309092e2cb4b000004d880000988400004dc29f1ada4be018000ad800004f88825e75ec9a1ab5b55a655f30533214b5d97094cb1c7109215f2b51b2),
  (0x5a5c3a474a545355580f13120c4c42888,0x427d95b4483c87e19bfd0421db5325ad119ace2533b0c3332fb16776e31043762e9b9d9509e71084b1c49ae01a7c616227e3f2e3b2b7b1794d0d12dc6c0d3c11ac7e8868f145cc3f33a4b12953a017c5b5cc3f45f799a06ba587c67804358087702b827c300011a83500601c27c70001198260cd89f1c000462080001210b1a18004843aa94),
  (0x42deaa052790a334790a940b18377,0x1081dc22888000025c5c229000009e4000115088491a84da0c895e760cdaacd2510de9081e119287a0086933885f44fd10be90883f692677636d84cc35107e8439351d44644b8fa68cbf724e5a028b04ac22),
  (0x66d2c307e9d3b05c9d62b6aecdbd7,0x3ab57753769f3240e3f21dc8a5f018000a57ab5774638e731ba2f1d9b7e524f9c61e00fe8cc66c9d9d16444c9d9d16486acc3ee40d2a25987dc81a66c607b8644fc6303dc325b92b5839d2977197947937cb465c04ea5d0c319203bc158000040e0b8450),
  (0x5c5d8e3c3a303c3a152b7d4f512449498,0x27c06000299c3ae0d3a9dbcbe018000ad8490547e1a4a23d478e00052b9f80010c825bdaa60bd5fe18c935dda6a73001150abbb4d4e600231ebf9d938fc926c884e76fd50454a9109cedfaa08cd154290081ed1544000049c2f830001270800012f0b45527c0600028448a0c209d4fa0c00053292f3ff8c27cae91e867e8300014bdecc3fe3339f80010f0a7d79b12),
  (0x471222442a4ca65268f2648553b27,0x121061246a8100014b1f3ffcb26000045c281f7000493b066d5660fb7b9248afaaed3d984437a51aeb7ef24732a5292d99c42fa24e885f487620fda4a6d65d3e26292a136c1ecb122a2c44fd3b9a4),
  (0x8b1924d9a65323268a521487d0c77,0x27c06000299c108675f00c00056c27ff38487adeb96cce9bce0004d25f5e8c4be06000274e628fc30b316d334995de01c4a95de01c4cd45491fe10aea95f018000a5a3c215dbc27d4891956635ccc10384509c0ee1145c00001250bba1d224),
  (0x2e84c241a192704c9f2291c57000b96492429,0x11ecd710ae2a30435aadb8218e7010ee045c05c14c0981480f78400008c417c30001188200008a204000119c0bc5418140f79000009b17c0c0004d880000988400004c609dc2be018000ae721a19fb3a600002b61537f4268084fc51ecd1cf380013b373ce0004ec9cfe00044a0c5cfe00044a0b9f800100e02aa70764d8e154800004d20000882044249d5020011f823f36833267c0c0004e8d09554),
  (0x54c582e34be5c86bbd8b5809d8b07,0x48a9fa701654aa8632ae769a12e918a5452a45d2314a8a6397350841562f99891000012e2457f4a17192000013cadb37e3dd4a8f9cec5e535733a500009da100009d8af193cd3a61d838de213490e6ee383e62f28443b9e05e446f31ad152771914741c6f292a496ee383f2772),
  (0x5c955a958adab53f1a1d256a4fe17,0x2e6add8d3839b0551479243b4f4f2432b7ec01e094c38d32096325399b74f3d2a2b19954ec1fcab31dc4da69446a1c8ad44c70a001262c7a82e9200001222a019224a958e1400259504dcb4d9a12dc1bac654ab706eb1998c955d1000022c4000714149bab4824),
  (0x3a442024498625496c4f2629391e202b8,0x400004a20902d1529b00002b657983db7b6d471224c2d413320000098848807e0daa5844c00029400004f88000053340fc1b640ebf4525088c0002a463afd149a1130000a25000004c8874d2a12850c00029479f4cef5332a2b7f9591dc6696c66600002521601b292b3dbfd5ae408e4c7b2a693759),
  (0x585f875b7043483c3c71430d11173c568,0x5c0000e06021cb7e5018f248000027460a120ad5c0b222a5849400029400004d8d12120ad5c0b223000009914b69ba8e8dbf98a9c540004f290754fed059eb30945b4916a70292918b8c2b432fd33ca2da9b8c38956cbdbaf42251e8f4d20213731424c7154002b65762ee8b5400314592ec5dcf28e02f28d30255c11e05c200034dc035028e2b000034d40200004a609c),
  (0x7ab15467262e212b291a1e212e4b53538,0x4f830001230a31c0a00144d10514f35210be0300014af831c3a0014af80c000518bdd770e8991f018000a11638657e12f8300012a2000014aa34558ab31c240abd9405508bd43d328657b1298a298a08b2ab8f9f3ea9a5acda262b59b49411db8932570f8669d30001ab2011830f284820001c1c05e67a373ab4840006aa8045ccc2a0f3c8),
  (0x2e2c303c3a401f19699048302e0b215d8,0xa5618e7ec9a63b96486bb223d865ee4fb926e866802fcb308a990cd005f96611840000d8900836508768fed15a3fb490000733010000458bc4328a8952be0300014a000398808000224682194544c000397808c235c4994fd345794154dbc82bf71af30c2707c925100001250be0c00049432494),
  (0x52652a4344d32660ba13e9b20cd17,0xbb0f87ca99ab321d4cb6c19126c940e9966a34b288cb291f43859095a55b9e033485fe8d0e8523305c58aafccc70a0012e3c68b5131c1400279c116a4c9850009a51a1be804b2614002774ab719c6632e06931c2800492f3884c5732),
  (0x40423d16163e1e45482124499b4c26218,0x9f018000a1121c0e9f418000a651ff217e83000144fa687ba740ed8dcd58e0280056c2910e8ad8711331c0a00144a04791aca0280052b2cd26c89818e11c918133d12cc8c70280051344e982a53c0000a594d8ec5000a594f000028c65aa246c929e0000508b33655d52db8c6e93288e1592),
  (0x497f49192024192524551b43191e2d918,0xa3260000a67287f825464c00014480000512000014633d56ad8d180002951ee4c7e4c22966a936b1626bb175fa66d11c750f5c9be49d2b92085980007088040000931260a48fe60aa57c060002968e60b4883fad62ccb2668320663651000012582c70a001258200004ae0ec797f24),
  (0x4542203d435e66be95c18c4a451e1e578,0x100031220084c007009040000188f005e02a600f3026a000003e880cc10001a0b00418051c2980000d04802000088101388c000071b80400009441381e7200001310be0600026210001c6a01000024f0400004ca08e8c8c00015b23e018000aa66400027c48a3e42ce980000ad9d1f0cc00056d080004e8ce980000ae65139e371c05000ad800004d8cdb034001362939df674c000056bfd13bac9a32300005529a7376eb987b13289fa84c00038940200004bc26094),
  (0x306f262e2630292c6e8233332730333b8,0x1210c2f0cce254ac702800528000053342f0cce263501becb238a590a2b7a63501be132a4a96428a8298484e338eccc30e1df6124000026458e0a0013226cd75866519180002b663828004f28e14b7bc0c94c8d5989cd95b961ab3138b0e7317f501f99238ca52b44d491298e743851cc93002a2f941200),
  (0x373a30373f41324e3f353535b51014218,0x94b034500ecc452137f16cf1eb88c7158dcd677242581a28074c22186f06fd827bf663000022211157e248a86d5cb953192c000013637981c703d2a2661c663b8d17f26cc6e8691e71187775c1c51fb91b93604d22584672c00046c6580008d92000235f2c00046eafccc11d3c90e6149851080e0334),
  (0x37b36a44c8d0ae852f821909226c7,0x210d4ea400008e41c610b90063a04460dd5004002846a010005133d245ed273d98c00667088e2612a088e2613288e20126eaa25e7b6a663828004d8b1a81491930a0013230d181b54b089800052b261400279a68c0db58959012c9850009db1fbcf9599872d5eb49000004c887e5a112a0200052d010004f2dcd9b15499),
  (0xc0f1f30771640d225ca1cf7fe5ab7,0x5004002947631c5513525f18c1c49c2bfb58731095f4d54e45a42a31e672d5c83910aedc79758cc312756d787833fd3294494fda588bc3b5444e31c08770448170ae03898b066c800004c8b1c1400264400004e43af551040b1c05000aa6442e40192811535771c14002699c2da84e4cec15b506c9),
  (0x4cccc194090a9ca3bad2e92e93af7,0x42e6313c64f360d7bc931e63c6c529116f51b1683922342a0c3336850a403428a4080049c34335cf4612592040024a100001363b1d5deb6544c000048c31376b5957749c66700346f3000012e279b6caf2528f92244e85e84464ee42b03249354d540252),
  (0x1a5613427871704c465d4786442c4d4f8,0x26818f0800011582c7140022b05e208264c702800538f02e9509a40002b64650140029448679849b31c05000ad650140028c7d8d340998e2800442080000508c4d649009c7140023e13101b30d9c7014002b6d4569c263616381400296060bde6f33200002321222a1bf6a963260000a5000045c2000014cd1437ed80001150a28283b12a530f54dd59a1390000a25040bb589429200014b0afacc9b19),
  (0x32952143cfa8a448991994cad4a07,0x5212b6a96b3ebe93a5887ecb31685170c8d0a44000009d19144b5527020014ca4ada00e49b2c44a559b1fa9f899936198244a96198244d29c1d2958657692a4255aea4b22ff2993ca987491fa0),
  (0x353b404849175351c149504f2246474f8,0x4c7a70b07007225a803d20f4ca624a31e38ee4dfa3511e370ed87fa5ae6a38c950c472b5633b808c2d061c400004ac2c70a0012b09c9f018000a25283064b857c060002940000294000028c58e05000a3100000a08692e16218e05000a119096f58e05000a66470b3ec1138e0280056b0c7d8b4e6703f0928998e140025446212d6b1c2800498c29d2244e51c38004888f53a3049),
  (0x85c63a47515f933c6cac29d3262e7,0x4431c14002645c3a93e060002797c18e3a0013cb8779a8c8c00015b0b163412a34100fb33e060002790eea4f9980009a5b9da16be6600027699da16c9b148761d0ea961d0ec9a1427c180009316034289f260002444f6e7058927c98000966e3ab6eaca000024962bb5ac845a563337d518f9),
  (0x30663a3a30333130403f3a185220bb868,0x2b34baf5ae3cbe018000ad9192c84d705561119178e4a388eb0c645e39158fdf931accf320030f28fc5762087cf30ea332afd4a4aedeee1dc87291c2cc6574e38011798cba5b78625262232e95b6e8ba98de0c58400008e858e28004742b1670a0c79000009a5f0300013a2f831c74002745f0300013309e5d2a7400004d8b1c140026c400004c4333ce5),
  (0x494d512e26291a2c2b3a1a923e6e633a8,0xa480004a88ee03df1252400024c72e3b8e3acb1c05000ad8ddad99f6d23199ecabf3cd1b11d0e25392aebda999c783a2647f8180d929ce3abafa932599086895fe232390f44e00001f64052a188e56ac6248043b6140cc910211b56e428ba94000014c80000538dc57964b2b7331c05000ada5b217855cf3846c63159f4583831),
  (0x449f4b294143291e614b50241921241a8,0x22387c980009785fb2000013cbe06000279000013a2f9300012d0ebd54d8b1c05000ad8d4d5d75929fc76cd8f930001270ea9527c180009286460fd47468fdf5666192994800004c8b1c140026464550d53080013ca52da01dc99d3000015b3b1fbcfad9b1faa8e59a6c2ba521ae8248c94db2d66e1b628),
  (0x266d2962537a262e0e16621e3d2524848,0x13f415f68953020013e334000134bc945bc6645d96d325d30000228c040002164044fe5a4930800246817e6a95f12a57c060002966100048b034cd52be26d7f09da323ebfbf8470a675cb2de2be018000ad8000212c045405d16803d260000847011150353ec914809b1a894e599f06000241042042e4019020105ab2648),
  (0x507029465158ab26294a291e8bbbd74e8,0x2c000024e16205f61644a8980000928400002844c3cb3b16454e7e3f853000012109b26f82195020009715ea9d235e0a694f0000289421f1f56364a53c0000a500000a500000a65f018000a6691f56364d2cd9545642da74e5429800021b40459420aac9c08417f2d3240d2545c0000123832000008fe040003cdc0252549f018000a6726040026e19a00009d19840012282cef74b5f018000a240000289a6040026a19a00009b19840012182f7205a27e8300014aff2a893a59),
  (0xfbc297bd54b678494d4e2b2951c676748,0x9863814002921000024f8190000045b8080007b78052a188e56ac66f8046e15f00c00056c8ca0280051c3420000a11a040012740b226116cc7014002b59405000a2868400014cc578c809f8060002b665014002861a1000051340800251062b247c4e38500093c1198afb6b2ccc702800532000048580e0000237c04000202a011094f53280a00144d02000909017f92119939405000a5f1a8893199f018000a2503ef6d897d060002947a0991fc334059138d0c9d4e88a20533e0300014224181841ba94d800015b3e018000aa510b900662804000200a0114e8c5268080014e2fa0c0005127d04cae359a02000528be8300014a7d04c4b959),
  (0x6f704b595c646e6e414f3a22412733a28,0x8bb42809be3bf45b1125cf98b3421fa3956c046e0d51242394f83bc339b132e83eb063368824ccbd81f160db6a5d304214c5e0c7cdad1ff23513ca113b189f02d33a1c06ce7ee290926c9c68e460167db77f77da0d61528938d1c8c02cfb6efeefb41ac3217200cef00a2e0092a188e56ac676805601217200ceb00cc04f200358100007bb8049c01609e80de01616c118064031e20000259058e1400259040000942040000917013c),
  (0x243a42879dd1382b2e2f3a303a2227308,0x22814eaa82000080c1545550800020105c1d925a2000087861173d8d42ff9009285de74292508b9ec6a17fc8048c2000048c38c255d8eae6ca1173d8d42ff90090840000908600000a24000028454d07b435d34c89cd49c72f732d5476bc1484e6a4e3973990eaa3b5dca47f102c45748688c3256e14aef93a41b77ed76d82338a93a2441f13b1864a16659dc2d52),
  (0x2c353741432c419c873e37413f2c303a8,0x41e7ba5eda44316948c81179213715bf3131114f6f061749e77e0c5628ebc4a36438c28c1e7b8994a44470f16948c0fb392000013c800009d17c0c0004e889b8adf8a6c08a6400026c69a00009a691e0c2e93c0cf98ca3be5cec92cf0a307f6352bef11127c6c2db38cddd0c5486c2db38cddd0c60db3013f6923851378d73c9629c3464626111),
  (0xaec171956ad99b5ffd871a53d5a97,0x295f018000a5a061b30a8ccb3c26bd8e2950b84d7b1c5376856896c16eb6ac92d59330b34992ec1eb7909cc048fd0842c1e048fd1000012e2f8300012e200004a42048fd2421e1db2a24a9400002997c06000299a076ca89323e030001448a71a731950400029476a69386929a2699fbdc6542a67ef719),
  (0x44a67a1c0651995260f23287b3af7,0x290781c30800011709c5c000022a1000045608c9087cb4552be0300014a000014cd25a2d1fcbe942d9c0e4d1fc76a3a496600b31e32292ac5cad4b5ca148983650a87e6ca2000024c5f0600024c5e3d109248f186cc2a32),
  (0x30766a94cc527ed690ca646650a97,0xa44d94b0c2b2d5278000144d49588ce25b61e8de7333240379c945c293725ab26238792b52000013c800009d17c0c0004e89854fa9c00009a66400026c6a4ac4619321e8de1b31d943499201bb84a9201bb84c62fad24ffa8624a319f6a7d9),
  (0xa426302e4c659c5f231e1e2024391e238,0x13a60000991a200009918d300004c8f98e6d40c5f30c22ef7594fb34575dab4dbc82be9807330612050000023381194e00004c8a4c20004c42fb68a9c00009e40000295f018000a59840009f1a5b45a700002699840009d1b128f4a57272b26e1c28949960226ab722cc244aa275b66000044e0c8322946c006d2b5c8a389),
  (0x121a491923aaa3764f2b2e47309449308,0x8ef027e01e09d00580000636c011849b16a2082f151a529e000050890000027e1a0c0000110a02a10d9d4252a60000532f8060002b6a02000518a3bbd81fe76654c0000a26808001423ebc366afa99530000297cb61c064d31f61b300eca3eff3c230e9800004cc230d8a66653b4b349ba5d33a600009f1a200009f18d300004f8fa032393000009d1c186c516b29da59a4dc4a9),
  (0x68f1e3c86e7b3f8b21d3a7d2238e7,0x13fb7274c7eb912a551050aa49089475aba67a1e68456923f882555f0628b989aa2183fd254661061d11636f213a0c6a1779008915b14f7c1f874444cb3d39bb7d488c49ae6a50ae073fe6513a3cc55bd25cad6738c89b9d1194d4221358886213424c44742994bbb2a328926933488e88b7bb9c548933488e88b7bb9c6780),
  (0xe9565866377863a82386bba06,0x8d83c1459a6ac460c8a1403228871914a450ed29da00d498c015a8400008885e0ad44f856a5800008d11135753a27a693470cd942650baf2252047e83b76506db54267e9a805c2d0),
  (0x219ae46aba2a08941b0c07840232b09c623a9,0xfb8498d036edcf9467418d42ef2011082e0102c0a184e831a84a96311cb7fac8f852a188e503564542950c47281ab23e14a8623940d5914829389d06350bbc8047420000898400011d0b0000089c1193a0c6a12a58c472dfeb23614a8623940d59110a54311ca06ac8d8400004c8a54311ca06ac8941168a9d16350bbc80464312000464293739c36335000056c65127f49a57ef3b3d9b293e44e0d4eda6a04d143367c992a188e50356454295c9423c7e9ea244ab10b9d4fa923806ef6c007d72),
  (0x4f252d181e20291b7819803f2933262b8,0x94f00002964e4a5f3bb3585b839321d7691ba854cf924a51b17e355b944012cb2aef5b998091fa132285f200ebc0c500075e055448fd10123f499142f9007560588a000eac0c74d3192a11931c23e3194322d96a0ffe9a245b2c697c534a2cf4784cf946959232),
  (0x2d70607d2c353aa36c6e371d9a1d23298,0x111598a60664a324a86239703564f378141847529a600004560cc63266ef2db98c92a188e5c0d593a936602cf2dbb88d58fd87bd524f3b9949366dc9f6218f772f7e1190952c62397eb19710052a188e56ac65c401a806132285f200e1e0314001c3c0557132285f200e1a02a114001c3406e400002661c378a9fa73c6ce9800027c68800027c634c00013e3df73116332089c1a7da01319324e85d4592),
  (0x129bcca3f2a9f8524f1989d416871b0ddab19,0x158ef8bbb2845cf6350bfe4025625dadaf23d3458ed00087163940021c4b1a8a100010a2a5b4469498ed000831c9c849e292a1000102348498ed5000a2549497b165de52f05753498ed000825df92dbec99318df45103cd38c22632090b900662c01b0d8000198b004f006ae41b6339090952c62397eb19890052a188e503564720a54311ca06ac8c852a188e56ac662401000044d0225813740554188886450952c62397fac727018a54311cab5639380a6c6d42345a864289000009e59242f9007250192000e4a02ad570c98c68058b38a696450952c62397fac72301a2950c472ad58e4602b11651a0e2abdecd233ac9217c8039080c900072101a52b54fc671ff5cfa91),
  (0x828e59c4b45b38be6c2e1089270550a852259,0xe8280012af7461e0004a800012630800084c174140009185d05000245066a8c4ec00010883052ca28c00041e0c1ee8b1a85ff201208307ba2c6a17fc804b8cdd8b4a100010682f70d88e25d0c00082c1000024c400009684c68b8a76683dd16350bfe402445d0500024461173d8d42ff9009112043289d0c00081c100002591a0ce94200020505d05000249300ba525d09f0004060a65929c306533a0a00048c2e99544c3a0a0004842b7d9d24845cf6350bfe4025c62612a2c4be2500014a000027900000a57430002161114b78c5990df9d758ca857e75d63332c321824),
  (0xe2d21e96149046a69170ac5c2b229a62af29,0xac015a89f150001322e8c1ec6a16fe40264480000252170cc7349f1500013cba307b1a85bf9009e400004f308b9ec6a16fe40279000024e10f07de25f11400056ba307b1a858fe402b6747d416e8cc99c2f9e5a600002421156d4c496311b4f592fb28000028900000a11b7ec0463749cc16f9aeff34d6b9aa074a4efec418ca9addb71377a50d82ae1cba27e8811881074300021906416079170b44e8280012cbdd18780012c800012e30800085c174140009385d05000249046ee9ed492000024900002545f1a0002497430002150400009284000091c137e3455b2),
  (0x9a302e58346a4e2e2b33262f2e53615e8,0x129b9f08b1a84a96311cbfff594afb75b85e4d4c8374ac7c76950ae958f8ed3254311ca03564ac2138cd15061255c6ba496000009b100001310abee914d940000144bdd939b422d2eec7ac93e9ccf6cf0b72d24bc6388d186f32db43e4324cf6aaa8ad52a36d55515aa674300020c810dae0da324e84f80020b814ccf4629ed4ba13e00082a06919e8c53da9),
  (0x39da8465ca42e3e254c60888c338340b82e09c34a,0x141ee8b1a85ff201210ba0a000484308b9ec6a17fc80484220080a030a283dd16350952c62397ffac9717412a188e551ab25c61173d8d4254b188e5ffeb25c52a188e501ab25c52a188e501ab25f0527309d283dd16350bfe402545d0500025461173d8d42ff900951000025450000097410f07cb2507ba2c6a12a58c472fff59262e8254311caa356498c22e7b1a84a96311cbffd6498a54311ca03564988000052a54311ca03564b6087ac9bbcccf894000512e8c1ec6a167f20144a41ee931a85ff201222e928001222e94f4f243294df14a862397a1ab296537460f6350952c62397ffeb296534a86239701ab29653845cf6350952c62397ffeb2960f74d8d4254b188e5ffeb25974d2a188e551ab2591dbadc0b18a683dd26350bfe4024974940009265d369d02a500a0306ba4c7a17fc804ac22e7b1a85ff2012a716d545255cce0136ed13000004942950c47280d592782f15609c49000009917c540004c880001230a54311ca035649a08a7ab01d9490933833dff4b9c68d70a5729b3380f4d74c1adafe6649212e788c3dd2),
  (0x7f8832dc358f9df22b2e707f21869b2e8,0x99242f90072f8064800397c02ad8f06932485f200e5d00b124001cba01d117b625423192a3744cc1ee8b1a858fe402b5d00a00056c22e7b1a858fe402b6176b2d5ad4ce58cc97eaa6e62c8680041480b20a00105202f199355105ccf894000512e8c1ec6a167f20144a3ae398220cbe2500014ae8c1ec6a167f2014a000014b08b9ec6a167f2014b4ac7304419af47c515aa4bb7fc6f8074cc6a17c80392c02000392c0209d44c9217c8039240324001c920156c75f48445eb496490be401c8a01a48003914035ec2ee033f11400056ba307b1a858fe402b67596786deca6cc4441f3a39),
  (0x38a5858af4bc326dbe6eaa48082202d48f289,0x1254311cad58c17c008be0027ea0090952c62397eb182e80142e40182e8018fd4027b001c7ea026350be401cf2016350952c62397fac73c805d6989a052c00000e7700a54311ca35639dc03213b4120a1000109202e8600042480b1a85f200e7500b1a84a96311cbfd639d4032f217259098d4254b188e5feb1ce6014a8623946ac7398050b90060a6004c12000060a6006a011695c135226350be401ce2010001ce2014254b188e5fac60a20052a188e501ab247052a188e501ab24214a862395ab182880100002530445d58430ae491924254b188e5feb1cde019254311cab5639bc029cec774080fa1152b2685f200e6d00cd0007368054f178aa86ff1a0c64d043c452f1ff98a534a86239701ab29761d030f417e6f51b51ef9061d102aa2f88a0002b5d183d8d42c7f2015b38bfd62f802e1eb6b899059051dd87cd729198d42f9007308040007308050952c62397eb18208014a862395ab1820801180689f8c38fc8),
  (0x3f37a9f54544374140353c41414845448,0xf661a4157db61d46b4c0dd2ffe4224d785000512c7b9a8587c805128ceed071c0ee0498b5e140014ac7b9a8587c80528000052b9ec6a161f2014b473b41c703b8126332cb4da3204fc94a2a2a5a6d19027e4a51abf6a190bf00891fbaf36194e7ee62a39d79b0ca73f731876e366fff9e447d46887b939a2258af73ed7f86c518a5b32aa172b98d8a23adcac27c223d218e31f4d48a8753c460a2a326a4543a9e23051),
  (0x158a4422f340ac66b143a5ca4ae8aa80a2539,0x21ac361b1d95130d86c76678e04e4923ddfa623aca53845affa000a56cbb3a9deda67b6a8f032936631c7720d3990952c62397eb18a30052a188e56ac628c0121924890485c803142008003142008cea99cc1cb9090b900627c01000627c01080d46a2253b1c31171211b4fbbb8540520a240000274632c00013a2000026e15a2ed9f0fb738c5c5af0500056b1ee6a160f900ad9cf6350b07c8056ce00004d891477abb09d0b0ff93d91a90000264674c0000572f87cb789eb5ffaa73eb1bc8fb4e71ae9b38f7d68a8078e84665eec0bb46f1),
  (0x68d31ae32666ce4cb8a993f369ce7,0x148b05e4eeeef24e09cde93e22339ec6a16f9008884db978b2c96ec952012e9911b1453889d26381400289430d9b5259405000a565851cd5eccb0d7b776439650a7ed34cdd942547651513893d26381400299c70d9bf253280a00144aac68b9d867280a0014b6ce82aaae9),
  (0xc49d4dc24269f11cd046180bc3f1a8f4b8409,0x253845affa000a594e1163dcd42ffe4029653847c00029653845cf6350bff900a58b67a0008e62c7cda85fe40239a68a79b45afd000452d7a8002296486b9e928b5fa0008d6bd40011b490d73d26780721542000045a084123b8a891000022b058e0a0013e3c284e6517d49211340004520b26140027459af445b434b95280000532c7028005333400044e0b26140026c6997a22da1a5cc8c702800512c985000991b558b3fb878115010002959648532d9edeb18cc7050009a54f506cb86f8448cf07a246d3a14c662e462a979bc930a712762b97222800002844bc19db19c98031851d79bad701e851),
  (0xd9daa3d65402bd9ad814a18b0471092dc2e89,0x400002698c9afd40013631931ee6a17be4026c632c00013631939ec6a17be4026c5b2500044e0c65800027a163e4d42df20113823d78a9d6bc50004c8b1ee6a163e40264400004c8b9ec6a163e402645b1500044a0800009d858f8b50b7c8044a0cd74166bc50004f2c7b9a858f9009e71cf6350b1f2013cb62a00088c163e2d42df20111836a94a326bf50004d31931ee6a17be402698cb00004d31939ec6a17be402696c940011082c7c9a85be4022106c554d6cc50004eb1f36a163e4027596da7884d4364a0008e8632c0001330b1f26a16f9008e85fa554800004d8e364a0008d8632c0001310b1f26a16f9008d8745fbd4c8b1c05000ad9b150004642000027c58f8b50b7c8046436da8d64b1c951568660000134b62a0008a8400004d8d88e9b929c9afd40013afb1fb97f199af5000444329c596928295d12a400023451a142fda3345afd000458c58f7350bfc80458c60001163173d8d42ff20116364949af0a000a258f7350b0f900a251b25000448b1f26a16f900891658a79a),
  (0x97184bc332d0b9a45e1b8e85c2b14a39c9089,0x1470b9ac7a160f900ad6380a0015ae7b1a8583e402b642e40188f801000623e006808fd3c2acd8d7828002b48a6b6dbbb1ca69d3000015cb7e05c7c49c7995ce448ff25f33a600002b67f02e1e75cbcec0b61e8b473af0500056b1ee6a160f900ad9cf6350b07c805691296db775df4d09140002b97dc0af5d2cbf34ad1c12272bc44c3accf097d71319815eba28ee61ec305d5d95330c1757666bd40011682c7b9a85be4022d05a06536509af50004560b1ee6a16f9008ac100004560b9ec6a16f9008ac1b68568b1af140013a2c7b9a858f9009d1a1b150004520f831f16a16f9008a4165c3bee24),
  (0x4c3c418b6b4c44539d4948a5a3c91e2a8,0xdb11728e730e897912336442c858c9b1115131686501eee0c4800004d8b1c0a0014ce28c3f6265383d9458e0280056cd7c4ea13dbbd9e5c469a120820771eabb6467365411e201c0ab8a0443d4dfdbc1b13190c8c00010ca54311cad58c4bc008db9bc4d3196e5121d6417f52d53e0e1c54a320bfa96a9f070e3217200c9d802000c9d802950c472835640c80a56090952c62397eb1939004604a862395ab1939004e1217200c9b8020000884100064dc014a8623941ab205404c8a887b424d290686aa812),
  (0x3c9185462130a51ee7bbbc0c45d430ac5c2b9,0x800009514a8623941ab21705038a1d5100009317791c409323131a0d8973d8d42c3e40295ae1cb59ab308190c1d91a0f347a3a66bca00093858f7350b3e4024e170668b1744d794001250b1ee6a167c80494200004942e7b1a859f201250ec691d249cd63d0b0f900a658e05000a65cf6350b0f900a6710952c62397eb18a7801000081c14a862395ab18a78010c691d25af0500056b1ee6a160f900ad9cd6510b0f900a259405000a259dd68bf933cf6350b0f900a534d3b05a14c8d9140012a243ac0cdf78ca95b3280024c653c0000a65dae90f72329af3971877a5719a15493fcd6216411b52),
  (0x19227c21246345f025292a952b29615f8,0x16e02f49279c05ea53845af4a862397e9ab2964f6c67b26ac464724e482519b3422950c472e0d592183b80ad2000024105080e02b508a54311cb83564bc329c22c6b9e84a96311cbfff594a000014c891bf5132061d6e126c759d362cc930c3aa32529c22c6b9e84a96311cbfff594b2703e83959951fce81765487f3a05d9a114a86239706ac9085da114508a54311cb83564b8ee2874),
  (0x158b93bcf85f38b88071b68c43f678f870369,0x4f926472d996bbc663dbba66bca00091163dcd42cf900911209019977be491422d7a54311cbd3564b308b1ee6a12a58c472fff592cc22950c472e0d592cc22e7b1a84a96311cbffd64b308a54311cb835648702376aeeb05926bca0009258f7350b3e40249000024973d8d42cf900924000090a05b62424922b9422d7a54311cbd3564ac22c7b9a84a96311cbffd64ac22950c472e0d592b08b9ec6a12a58c472fff592b08a54311cb83564830336ba98da3c0f331c28004a20c4008185afd11868422950c472e0d592f82cd5451e4900000988400004ec2c7050009d86114a86239706ac97416e25c51a14a5b058e028005736254311ca0d590940800318d00240605b4843b799d3000015b60ad22be5616c45961d83b0f581918c22950c472e0d592a8284a96311cbf58c61c00c2b48af8d7bd119e6493b6dfca27a6695816d2266be675e05b488ef39),
  (0x1d2627df1f71149a26060f024161292832869,0x19fd840656de818c8d785000508b1ee6a161f2014224383237f9d52c24d7ad0005330931ee6a16bf2014cc24a00014cc24e7b1a85afc805330928000514276b1052934a708b5e950c472fd35651329c22c7b9a84a96311cbfff5944ca708a54311cbe0d5944ca708b9ec6a12a58c472fffd651329c22950c472f835650c33b0aa946136bd2a188e5fa6aca59461363dcd4254b188e5fffaca5946134a862397c1ab2965184dcf6350952c62397ffeb2965184d2a188e5f06aca0862f4f3b6c849400029c5faa5544d0928000528b54c1da596c68c264ba8100014aff52336350a542ff648c31a925440000a51f8c82384cd5162eb5e0a000ad63dcd42c1f2015b335ac4d49),
  (0xde7a19242791923659199524a41e7,0x848a00015b250200028616fa337bec748e4d0200029c7d7a264994b2a485a2f1b6b18304b6d61efc99432a3a8b46c89dd54b1d45676d0bcf4df2aa16b998b3aa122800056c8dd4527758e7d49),
  (0xa6aacac4e130a4f6312694c8e5214975e2469,0x1467400014b0d8212a58c472fd631ff002950c472835641bc0200010ae02950c472b5631ff00218011ea8cd400015b09140002a99186bc14001562614297f3b0d7828002a4440a6a4404d8d7828002b929a70c933880a230ccaab55dc0a6335000056c91a50000538b6269c144d28ac8116cf66335000056c60b5a26331a50000508ea2964515a6335000056c669bf44d09140002b679d4a034b3aef9ab4e69921250000a28685090081ab52c24a0001430800005188000050c200001470b5e140014708000053c342e506bc280028a1572a),
  (0xb8a954932591034d94257e06ec6fb83ddc4d514a,0xa1d566753f35f8005e00254311cad58c87400c3a00252826a320090b900605a0050952c62397eb181680100065e8050952c62397eb190d80142e40190d801658812d16e40200065d8040018158014a862395ab18158014a862395ab190c8010006432005522d2b10c4a88090b90060520050952c62397eb181480100065c8050952c62397eb190b80142e40190b8019b53f5e012e776c4090952c62397eb18138014a862395ab1813801da0214014a3fc5e4daa71305fc41217200c094008003025002950c4728356420c02950c472835643580a4db11931596b7653ae108484a96311cbf58c08c00ee0254311cad58c08c0080004348080004204024bfb08dea5cf1cc8320611217200c08400800012d408003021002950c472835641fc02950c47283564338092522bbccf0e9f323c610a12849400028947358f42c3e4029c58e05000a7173d8d42c3e4029c7842e4019068014a8623941ab21940400020fa01000641a005100130a6b1d5ddbdb5f5ef091c2946134a862397c1ab296538452a188e5f06aca594e117358f4254b188e5fffaca5194e116392a188e5f56aca5194e1173d8d4254b188e5fffaca5194e114a862397c1ab29450952c62397eb19058014a8623941ab20f6010000863014a862395ab190580100000a1e04095c6ab5db973b4771412e490d29c22e6b1e84a96311cbfff5946329c22c7254311cbead5946329c22e7b1a84a96311cbfff5946329c22950c472f8356518a12a58c472fd63209002950c472835641e40200010c202950c472b5632090026800a331e2b87c9444e407504a428cd400015b2639ec6a160f900ae5af05000572c7b9a8583e402b994e11735944254b188e5fffaca1194e116512a188e5f56aca11941efe40ffbde9b64afc025feac31cf6350b07c80552d7828002a963dcd42c1f20154ca708b9aca212a58c472fffd653329c22ca254311cbead594cc31bdbdf375747ca1f2109810b4329c22e6b2884a96311cbfff5944ca708b28950c472fab56513d6721c456114f5ac7960f8555a194e117358f4254b188e5fffaca57358f42c3e40294d4419e2db9263f44af20e0f45a1),
  (0xc3aaf4ea6c30e8b65e9afbab6,0x4281f5d33cb931c61f533736c23107363da2926f40fae7d79c912e108e372d4119a5fdf832276e2d42c42927ba6bd2d99c96acc7af73ebc118c132805091daa9a284c73ac2491671e330b64ed5ca75bc54c39cd0199d2),
  (0x4c9a3ae286132b5c78c9cb9e9fa47,0x90f1f93092976929d32800021c55b5e64a2d3336bb897a74dc1a84b20d44d98836e4922e3c022cca5aff7dc74a9820a2a82468aa1283455100001230800042c343c22a900001210e00004242000026c43e80d4000026444ebf5090f091aad9),
  (0x888143945410ab52852a940a94197,0x28100014af9496b9261ce3e2493c50bb0c6600002521a01fa92323e7ad52d27800049432e42044d1fa8844a59954cd3cc9bf911d25a6c58566693b8126a127c9556e60cc20eb81248ae4c45e654972622f330e4028),
  (0x532a3a22333b5b6ca4ad69434048585a8,0x1f018000a579ae43098ca6384c0450d259a1cc20c453c46ea9862408b0112a9862417c0894a152ada42000047a0cc13b08796b1e4400004a20f120f14822bcc10a224000049e0900000274400004dc214ed550aca5f3146460000ad800011b828000026a10f8ed3bd62bcbd46300008d414930b88245b90b8e2526170b2bd26cbdc60c73659ae4d53289d555fa38a2f23a19c600002430581c26b3898f924000013221f12b819efe22),
  (0xe0c171230793af5351333287902e7,0x242c4803ce0800023918822dc0d9274b09f56cf4a91613ead9e98c0c26720a244e2b7488911e832522cc95226f64ddadcda353f0001ea172c66861ca8733c78e25d93a6064fe7347983f509d5455a2b1c2089248186c75ab2),
  (0x55346250276350a3542c262e212b2e228,0x85890078e06176bfef0b4d0319c1a89bfcfa172401e18172c6704cdf3f3216090088410811767a138221767a2000024a142c090092861767a48f80c00051344e0bb3d4a7800014b29be1b00014b29e0000518cada688c99253c0000a117d60d4b92a5929ab3cd99e3bb3ecc912ca5677a29a2d0d3494f923d1ce5985bb397113a68feb7848),
  (0x372d0e9328ccae271e3a9265d0d57,0x12403a2a885c9007ca05d6651ec844d9faa53c0000a594f000029994a8afb36a33a73b61c493063dfa8b91b291aca6320a5380002593c87109929c000124d255ba37b27b2add2459b93513b9352712b13250b1200f240c31254bbfd9),
  (0x43303a3f442620231f234379845029298,0x1000009e663c7134ca82b6eddca5a5ceb4e0b7d55f1190b0480458c849a9221609008910fb3b54ae760444c3a29f0951ba29f09ae049aa11c0889aa2000024507426a4fa400004860be030001462c7061aca64a7d060002846900004820a63ebffe46167e8300014cdb377a853a6cf57bddb53679971bc69),
  (0x248a305d191d4420281820282444592e8,0x8885e2d34800004f2000026e142c04804dc3223d144a69a47ee74f66727c3c0004ec25b76f0e6d33125d49145fdd50400029632bb9f64d444a6892c8d1e566cd7017a541484c92c8d06458cdc22f161a4000027472c47a1894d8be018000ada49522726462ed6e7d5e9),
  (0x130bc5c353e1355c85953a15508419d49e4f9,0x21fa143064a067e76772a546cfcecee54d040236a3749020000f7e028589007bf0176b327434821c0f4042db986da172100002228142c12011140800023d815651051a74c4c458f8180009984c16044bb891636ffe55120000134c64f878000988632c0001310c658000269063242f04804d209ed61ee7d0f77466e29d7c0c0004f8800009f1000013382858090099c19c77dbf00ce91acd719f0300013a34140858090099418fcd8a9d179bf27128c9f0f000136319600009b18cb00004c60c6485e090098c195e5f3139a09a1348a7ccc0004c8a63e461f529e1aeba17958fccc0004f3210cefa2e34ce559d346421140f29d2a698c8e8c841d45b8fddf987fdd1),
  (0x55fd5ae4cb90ab5250f99574a4327,0x247914c943295300002998c29c00026c5d6345cf1333e93c5f1949e33846eed399e1b38fec96eed2c253e99e3788124e77e980332a45fa600ccc3f504ea182d0a860b4443cc3066249cf180013cb8db9ff90ca00001348ae127a9fa515acb7861e79),
  (0x3278d957478cc34890e264ebdae07,0xa7011a478e02354ae0236906a121612010a260d44e7a5ce936973a8000219470b37f01223c76eeb223c76c5b3781294133baf1c48488baf1c488c240ca0d0c9250b903283432a594f000028c576e90ef4e29),
  (0x42993afa8c17403148f406ea52247,0x5da1f424276b43e8489c0c359cc924dc0c359cca53c0000a594ba43879ea66c88e03d2d49e558845e3b990b090081c1381609c113080001150a1609008a8662a252a54a32c00013631b52a800004c8ca983b23a5b1cd8992515ae9992459df99),
  (0xdd711999b34ca6485244c60b982f7,0xa32c00013cc658000274632274ea0000134800009b176d3592472da7884ceabdd28cb00004d2e70cbe92509c780004ed2432fa4984fd1a4d8e7f812525488eeb3180514a00011a27988734494a0001163931e02f9653cddadb7e4d2719a0784c5cc7fce411fee951dce411fee9),
  (0x1c35324da61931471d25242a512629248,0x4080898400008fc188262000047a0d81c92700008ec121875b6552b9e180014b38000472080000532000014234b6cb587d7a9985c2e4ce64d2780001478358213ab2c105d4f37238d24ca9e1f0664887a94d92a58c9800029681ea5364c2b125f764e4963f876988e24cfd4),
  (0x56b94afa6ad9b72f7119d42ad4a17,0x236d99b12749c09a603e272adb33624a991eafd34b265cf0c000a573aa05ac8aa65b6a0b1c692158465977b7990b0900808623164a1520000134a1612010a222a5e8f276d3e4cdf2e0d27118b6253cc951ca264ddacdfae5322029aa0),
  (0xf326902a332a3535303321394739562b8,0x94e11f0000a594e1173ff00029653847c00029994e11f0000a31a586c91934c35919994a708f800052ca708f8000532f97695a26d4c930d5f4a647f8ca01daffe6c986ae6a32a1f1940247e7cfb3a2f031d6c4658e11cba3749064faf56119cd608b30a2000025219c5ae900001270f1212be44a4c610a3f2f5bb3cf06000553176da0ea854cadb3362929),
  (0x1e2126291720314b9e41b39da06295518,0x97bfeba278cc9a492c36120190b2854872a65b28049fb4f405ec03ab61c90244042010ad6a612e904000103c0a16120103c0800040f80a5ad4c25d2110302216b53097488000096611c000241061142f090090413dddd0fe21fc90000124800012f0a1604804bc32bad25820ae2295847000096861142f090096867296fa508cb711ac10b024025619d3a06e27f22847000094861142f0900948652040bd31188921143a3dd13db1d3c062),
  (0x7cc583a32553f0c7e95a93c8532e7,0xbedb732a8e1a0519821e107e952468272efc9b90dc61f91c57d4230e6aa091aa85428459aa8a11c00024c611c000246184dea749000009110000242170d8d5254b08e00012cc2380004b8b8d171dccc3786ad1032a461ab440cd0e178d13c67d024961b0c06c906ca1527d69),
  (0x42c4c2552dd3445c54ca79d559b07,0x22e72cf253a31142efa9982b33491bd7e1c9324a9f1e36600008785621d44c98837649000042c230d5fee6513256a70294d1fd42647f515131f92c920000136388586ce3f3299180000289543f542354a5534ab3cf4f998384e18e652),
  (0x81f32255c89f2442c199946651237,0x12858000040902c190000099848000013908000407022cd519180002b6400001370899c5b34cec088990c133b00326c7d7d0ba80000289b7210d24caaeae9668f93402532225512ce33000042a0871520fab34eb496e026601fa922cbe7ad3ad755e09),
  (0x1a7ad3c85a33422b2e2c444f164031528,0x4aab3d1465800026c58100000f70bcdb126925196000099100001322000027c5f0300013e20001ea1357196432a323000056cc80004e8ce0003cc319e00009e529676b0a55a98d300004d31d43b51a6f7e63a84e50ef41cc0001f44b9d13e2c90bf4bdc7f4a7a45d9885e9909ce81496480003d2754651f6d2a40007d66a18cfb7b0f34cca040006de04f00e6505703e61cbb24268000011a83298823ac8),
  (0x2c303c3f1a262c403a3590345c35331a8,0x9c4678fc1a49e827163b1f29cecbac7b6f5311448cb364c4c432635a7a344cb8e080493171e2f9f654232215dadce37d34ccb19a192cc7cd078cd0c965be7e0003ca0bd0b9200f282e91984742c31a0c6445e739062f4a950b00900a5a5739c8317a658dfa8cca66e540dfa8cca66e61a3550),
  (0x3d3d499864d13e3c855a933021297,0x75dadc261609008f41986bb5664a545283226670f7754100013b1b62c892670ea58c90ef35000005132e4c884ab933a13482d1892a0e557646b2efec4821a9886eca53800013ccac3abd538000134db9319928b2aeef759),
  (0xa74d4ab53355f454b95b3147ac647,0x14a7800014ce30a19c9a4a54c0000a2646828691ecda2ece0f7a67dc320bb9952b0c82ee6642c0240299c50ce452523414348766162401f58100000a518a2ece0efa64184f536b26592b1c293a61bf5ad62e93a50dba603ff9ae210f093c98000013e2000027a1774a800004e8a1600900aa51d268d),
  (0x2e151919212b29367c915ab687f678548,0x1b6782dec8e9ac12843b04a2bc4fe9086ce5929c1e257453224ad5779a98580446c8e89020000f12028589007890196b339fd48242c12011b408001bdc06d00c041f2c97c221140a80fb64e88b6a293144400004860be0c00048608000124c0d7b59dd4dd932cb894a78000144a1060855e2e09bff25f46c8a53c0000a500000a500000a650b00900a6400002821a22bc5c137fe4be8d91910b00900a2550bb094400b8a54762465a10c492645bb1783d1),
  (0x9ea50a65c855a9350a1ab52790ab7,0x4d3000009b1314961959a15b9e55ecc70aa6c9236e7cfeb23bae1274d4a6384508492cdb9e3ccca916e78f333306014528000444239aad694a00011e32236604a7992a3e38c9bb5a83eda677005689e3331124e186c24ab2),
  (0x527932f2860c9e34aa1cb6161efb7,0x36ff641919906aa1d21c79f82928c5d7494aa53592510ec92958bf1a56d46826426aa0a204583db42000045e0e8583db4400004ac3820ca8b46499ac29ce8c52a4f0000938765a8125843988e166237fe72524000027973c60004e8ad61b1fdf5072),
  (0x57458359ac17175ec509e3c7a2bd7,0x95da55dfd530b0048056caed2aefca986327f50bf391660a76db6e08d08e00012cd832c66d921de13878474a99c270f08e9ac19713000004a437200001322af152235009dd638b52753d7e098858945242c04804f282fb3f5000009a4525c0c9),
  (0x2b33273033d45320222c6e52292126428,0x479c83e8fd243a1d51a449f347ff5929928ce720fe0b4a6f30a82effbcc618001e1405f0c000f0a0304000f0a02d8600078501d584a8ec848584804050228050a1a0994850d0bc290a1a221c194850d2000013cc65800026a166854be129a600001330ac94ad686695849d3bb35c4ea824ae1ad9b6ca421910aed2b66ae9),
  (0xc6792dd48a95a942ad2145925bb37,0x9d3000015b00000508a1a009b69d0f64cf34e80327a0fe00044a0b550d0e233d3108b056b54cd6e47c44c8b2a8967d9b81a8d4834d5f2abe4a759544f76ce960d63acca1145422e2221124000026c72e3c0742ca646376b6e0e34c463340fe1df9),
  (0x24926b90262c4e5b3f2b5442244b4c518,0x8843da2749f26ba70004f2f935c85ce9009e67a0a1224a0000134a1602402693928a8facfc9ae9c0013af935c85ce9009db79200cf94cbd778ca4910f1d7bc465480000a66b5ca5ed374c858480408b05af9bd7f4398b7d5f56c924ee635e8fa181d4a1612010ab18cdf09836e60000f720370182a0a60654150b400001188363ac0891000012b0ad3faa9f0c900001290b0b13bc4e0d2),
  (0x2c49823a302e2735332227346d303a148,0x2a116fcfac92c0000136371db34a6544800012e321612010982c176b640354c5d9903e96a22232af383c0fca54ae70781f94d5f2e6916495b76b607347953376b607347982235c9220cfdbf8b248c77ddc70fe94a6e7a17992014ac98b8eaa867e6762115bb8dc862c9b82385b6119b228),
  (0x334d3973562b582b2e67c72b2e2b33228,0x7b431b87abae6d073cc0009741446651000012b0bdccb4800009485cf3000259068700ebe25088c0002b6c428a4afb2ccab84911f69990001230aedacb4969879957091b5ad22d659e6ff5cd27a1664804a8a113b6e604c3299000126329b9e85e648053329b9e85e648052cb5d8d16b4530cfc2034549c9d335544f9a67e068cea4898c153f4f6e6506de9e8),
  (0x622a160463b9826652320b8ba5d171485c309,0x80000965cf300024305cf300024f8173d0b324024304729d48000092400009041000024e8142c09009041387b9a9573cc0009785cf300024d8173d0b324025e199d189db410b024025a16eea273cc0009585cf42cc9009585ed39a508980005128c0822c1429094a708b9ff80014b29b9f980014b29b9f9800142329b9e85e6480508ca6e7e6000538d34142909b10b00900a66dd9d8dcca94dcfcc000a31a5bb2a593ea6631ffd08a39a5373f30002995ebb1f6399529b9f9800144ebfadee4aa665f4770adf990b00900a252dd8f610c99aeca79f629867552d7a352),
  (0x28232c2c305753303c3a363540a3fa648,0x4396de6920416de69209d6968eb590accb6e46b48b0265b7235a4a620002697ea9b6a189de53100013b4ca9b6a189de66eb05e4e379255a08741b31a88a95410e8366351186a0030d8724025480a16bcf9011b8044050b5e7c81000079a807d00000d17802cc020e17fa1d8cc98820000f3300800043b0200068b40142c24021d8100008310134c924dc8579510882821010d9ccf5ca75ccbb88),
  (0x7a2b5f3a1b222c62812e2b3a27303a1b8,0x1440000a5a4f000029652ec78fca05cd36d3e7ddd2a707f000229a5c09a5dbec728b5a85230da508d23dbd0a45c83122a0f22e41892c8c9f0f00013633b84eb9cb2a9193e1f000144800009919768e88134cc882683b6735e052f7cd4a7ecc05dc8b0211a288c3eec90e6fd3ec7fa48d65fc8a323108c3ab280),
  (0x2a2b35302e491b1a2a5056855d3a353b8,0x2cb8e5cba328ddad1322536cc79279711118779a5f443d2a5734be887a642c9007541a82515011e515026da2a0a42641832428c00022e16e9db39b3228c00022a12243b179e2a4a3000089860f947c0004f3726dba3b83942c012015b1ace758d3acc4606b39d6315a111a53a3e10e5bf2492a203d608ba22),
  (0x795d3f3046b5413e3c431f1b15151a268,0x29c00009e633c00013ccc998095dfe50b0048056c69ca5493187110b2d9d1cc5b774a34e46108f8fc92113950dd312f6d11466f835d7c0014b19be0d75f0005331d0e80385fac20c64576a50e9319d8c532f8d7e8dee2a28d5da207acd75d3146e1a1d8e4871cd519c2595011e5950296541259508d489a24dafa1524),
  (0x218c6bd826393a3a1a265329151a191f8,0x210447751422e7f80012e308b9e85f92012e32bbf5e92000012a285812012a321b22e4a9000014b2a6000052c22e7f800126308b9e85f9201263396209726988d9adb2929702e60bc45ca356a1c558328232f5a4dd6d91288d21bad12e6184f124859200e082c186a768b23256a4def4d31282446250a35894444df5b4),
  (0x3c374040432b771b3a305b4523218d2e8,0x8f1ff88b651f110a1ff88b651f1110e61af2a32a1e18949325b3f1d0ba5445b8e19100b70069c62c084044c0400038902859200e2408000e7c0cc09607cc139f80010482eb85c000040e0cc400004a8b9f8001028329d490b00900a250c3dcd27d13950984141889466a0000ad84e5173df80015b433c425216576de4f24b29),
  (0xb26903f5fb15b34eb1a5d60e8b3d7,0x8589007e8582ae314f573ccfce0a1516d44d10000126370157092456bf31949952580004b2000014ad767466454db6c8e0ca5247c6382a6de7322c729692286825781d92444e7340d854a950b00900a5a239cd0361533dde6bf9dbe48f2e7d28fa0a88d20a810000ea261640120),
  (0x49483c7418423f684d292c97702e272b8,0x48cecc005b20a81038a98766002d9054081c6c8000070e0507020000fb82000385028589007dc1382b085c27c30001190bf4ba888000045c2bc05e9000009e5f0c0004542b05213250b0048056c71a0c8b19164c94caf4c422e1dd4125193e1e0002798c9f042fc4804f33d86acedb2800004d285809009a56ed2b1aae9b910508a0ee6afe94c9b24f8465a0dd2),
  (0x6e815c332730331b27273033151a1a218,0x200001322858090099176e85c6b285824023450b012013cc8b153cb06cb4c58800009a506c17b19403ca0d82f63275b99bfa8abec93067ea98a1a43b274d6ec12e690db684871c63c489bcba612c93067d3264ba437274bf79bce6bc14122b82856d44d11c3c2824),
  (0xb301dc58634db1627a34c5c8b12c7,0x800004d256ab0952100031421a9d98c2d1c518c233c0c3cdbc4c49f5b3c31c47d2ef51529b3c31c47d2ef51a604d02ae0a8000082c1b8400008b132ea26ed0ab4a72c000473a234004a1600900ad94951dec656aed68a21e994111cd42000044c2858240226196a3e89843c3c2b24),
  (0x80ba5713299219331e5265254a227,0x1000009911a25609301338561634d34000f3829ef0b5a2549c800122334000f282f2a676d998eccda50cf0b2825a54cec2334332a8b7105a4800038c80986cd712a0400052c3bebdd4466786bf45b235c85f2c54d179420bca2c78cabb4),
  (0x3f31374046904e4b444719111a33607f8,0x4bb32e49f8d1603194a79ae5bd48423bfb55435088a3a340e1e2c758c488d42384b29a02ba8a8400014cd27400014cc5e6935e34156cfdc69c88d8e9d34816e2d919233c1e78ac3481cd631b6a6de0b0d18a9c4577c8737b4b85a2a46c409810c6086054c25000004420cc4000048c340000e5e02f34ea5800004842000026c400072d0118093a),
  (0x582e2b3346677e84b247521a192a51268,0x27d06000289979a308a38a7e6af860cc399f09a87f2a4776bb913146e642c12011b0d845e5080001190a162401eb068505e5121609008b840003d2080001262a4bca400008a850b1200f3820000488a040b5d42c12011308000794194d0bc0900a5000025919d9049321609008886648a46a485a90078419b51a5f09822a5a228a96923c3c96d8952be0300014b40f25b6261542ba6b2),
  (0xae617b1e26273c1a19262641151921748,0xa57c060002940003c5808000e0b00800009e680fa8760000f120200002690e78c02542000454344000f0e032899a48cfba68e51534a561f4544a68fd85decf7f0116ddb7c2d4c1469d1151a74995e519a4ab2a6eca59eea02f17f04fcd14d195421e65516c790d249f018000a67000076d01386cba032),
  (0x1c2997f1b4e258fc7d29934aa35128bc9a9a9,0x290c80901121542000045c200008dc142c12011708000223819616689f0300013ce0000235040003d380d0000389c028379c3e493e0600026900001348000233040003d280800009b10001c4a0142c04804d88d3f93b0cbe66000276640008c419a0007a301a429fc9d866000045e080007a101c42c04804f25e57c2c64a640008b419a00079f0147ba51c9834a640008ac19a00079d01a3ae947260d3216090089118795efe9920000f8c09582c705ea50b04804530507cfcef4b91187b61a52088d1048ac342505088c34244000048c2c068ff5b19240000f1a0200038340200002645e2bf578e852),
  (0x66634f58584953525d615c610f1e3a9e8,0x24ba6538b22ecebd5923a714a16da4641047a7edebd1208e9c328c0d21d06f6d7e66d125ab7143824eb6dc0db178a905b8a1c1275b6e06d8bc6133933405bf1f9d6213e1e67707846e2b4fda22986642bdf3390e00dbc490cd2e493306f11bd6718210eab78962c2e5cee85e7021861a0efbc2087419e509e0309f540fc8ab0a8538a3d24a8c30c023100380b901780d20113020000fdc080007ad0142c4803f7020001f9c0660),
  (0x225521f52d702fa6c1ab05ccaccd7,0x87e04fba8238169dd4245abd7446171c534924a16f0d8f80654af80c000518ae5721852bd323e13076454be0300014aed771dc8edccf5beec85c791a75ee0ef464465ce130667349dd9b115d9399882822d5f5927c0c0004c8bdeac6d821a5000009e55d83cbf1339),
  (0x2128222734368e3a3a593c4352543a0d8,0x436fa4d021c80f8c482301f18908c64c1699108271047ef5493070a94804db9509a40002b94c8c000e30bdc8dc84e72dc22e24b0a86fa8498b6f207cf5186a6318001d45b78ec5785af331a326e985cb3242282c2f17dcd14736a346000765f2edc94c88f2518001c995c5636b859113e568cd1e27f623780),
  (0x611a0ba1e28d67a88c99e364cf1b7,0x29adcd5c2cfcbba0c2b4705fa13a11a921d6649552a498d87617c5b9426633bc27888e1e7273c60004f2e78c0009d172b9540000269000013626933eb1d767c498b22940c2e0d5242e0d8af294642dad5242dad),
  (0x60b983566eb1d97eda2c3346dfb17,0x28db802c9ef4a95700593de9b013233e46a4872d0532c6479522d0532c64798878660286cef9273c60004f2e33308a62c2711400002690f9e1b3c96718c56df3c36af441218c0e74bf836d88940c17bccede5810a2a4417bccede5810a32d4d505c14d50800011a263ae80910e4250e033a4),
  (0x6951d193eaa72b74953306a8112b7,0x91d2ed6891a29e7830002b66332f5ac7b973b31e49c88f4466490513138add247986cec92e78600052b943ddcd8665c25e1ad69414e318ff3f302336c71662495fa64b8ca78b274f64ea553a1fcc792c233a090fa148c5ef24581fd2fe564),
  (0xb0c1d34b2d59b160de0c8830a6cd7,0x1cf0c000a571b031ca375730b68f139c8e4b137c2ea7d5008c9398921d8f294a7800014b2b8bbbc0264e695b68f131b2e517973fbefbbe61e7484cfeb496dd4ebf3b1e50b31f2126e8446a58cbfda99522462eef369b9e5d261aee30000401023003050800070501a050d1a294000e06027b5f072494a00070101b8e5bcc32),
  (0x2a4c4f714d57588e3a3a91696b4869458,0x4fc02e235011f0000039e80ca87e81000079d01d4062a87e820000f360330000043302ad5a81210000231046a452928c8800011782502748dd85b490000e660241b68705f78e529b00002b64a4000e62030f0f95a179e008f8e2abc3cde5c63e2372e14d7ad98d29e0000518b0000109409809064110fa608a4c00000a11845e9a8953b5486329e00005323b8af232d15d45146898fbe0dcf559c854653c0000a5857cf80ccdc968aa323c31afd048df1a62),
  (0x8b211ac7353e697ede0bf60decbf7,0x4c8c6e6113a497f28915faaaba7f092159c66ac674904878d4198c8420c929f700ed222000009719c21b0e38792000013c8001a1a015aa8614a904388a698000d0b00a6f506884b5b86312dea08cb3fb34c6547d9cc529622488c77b057a1b498a2a30bef3c924198d38c0453b6e4468fb36c7628448000726417df7d27511831452f4357c849af31),
  (0x465104052994a44cad99f4c994a17,0x63b1630133745118213a29300000262150607562253a0e49a412f0f06450d54459d2e0977d3b322bdbc4c94b92a805bd97dcba0fa335f3109a53d2457b78712acaa016a64dfc0e3c3d303e8e624),
  (0x951c69baa5e9a9ee762215c78f197,0x1333c57e240f737adb8e887c5815b319f26919e05f021e0800021d050b09008741785208788000093850b024024e17925020c774aa5844c00028c61130000a7164a66bb23879ba844c000295d8b1e499c11d8094b5b5e2834d32243b7d3b3f6f1338769a),
  (0x5d221a5913932f5c693ab60bd6357,0xe5fc14e42534c40004d3721064865aea0190bfe27704a6c3509a649000009a58eeb2bc1653800013ae9765131234dbe62d62c91ce7077ed94a81ce0efdb299957942768ed6d2458609664764a3eea6676e52a3aea6676e530878963b54942d04e7309772),
  (0x42ad748e5c293342ad5b3287e7547,0x9545c8125257da6433254b6caf091a68470000931601599a284b0000911920007f413cada9d24a12c000259920007ec198e4cfe32844600015b0bb5a06cca4eb19974dfb7cd2c0261227cfcf521324b844ba655252c0b16ae73f303551503285d2c9880009b1657a37492a26620002646b2a765159),
  (0x4c8cccc92509a254910a934fb5e67,0x132c0d180952c0d18098158fa534000f7c09ebb7e2494d0003dd034aedf89260e2a22e2a58cd0323544dae46a0499544fbecd9fad20491a55347633700fd4508b00009e701fa9426c0002699a00079204f5ff0ea13600013b34000f1c0d2bfe1d),
  (0x519b3e6730696f2124194941404229198,0x12c1903200000ec202c1880000924150000025704000092e0400075f01196000012a83c1b354a6c0000ada81000144b3cf37d922045b769c9a1130000a250000091e043eafd428600014b44000fe409f51249c9939e338918ccb1cecc1f3aea88001f8813ea2476931000004860f05294a62000279668143a9880009a6d7232925265513dc33269634),
  (0xc53642156add1e42be9ab748d4387,0x14658000279c000025c46a15a519e00009a4f5d19464a33c00013b4ae8ca32676c0044939e18fc6aca77693d60b4bc59824794d8a233c2af7442c388492480ab77a7197c06000295e6b78d65ce985f9662d4a4b3426479f2ae08d2761d2408713b0e920b502529b5b2290),
  (0x2e30573a272b2e3510181d902e21561c8,0x50eab1a6d79b3445b96fca4a32c000134ed70759830e47d660c07201008ce0c46d764ae2867ba0a47f75f79d1f4c000682c0143c2e0e28ea352cd18275420000a2693a0000a24000d018032b6a3c92f176b42e834ca23d2c4a1648038140233052136198411828),
  (0x23501f34538d69386d3c3e2a2e83a85b8,0xa5867269321609008b4168228fba13328fba2d06782f13c592000013b0f0fce71b6b295288000050430001a2f0051078cd0ff9d4e68c4000d168031d990d028492230d990d028482234ca1600900ad9466136afe1da318466136afe3523138730f53d2f345464d8f0d1a323fb6edbe3fa6000045428589007820516377bb84adb942c120113080007fc142c024029504fe7c2013fb08c0001fd05e6d60971f9b022),
  (0x54621524ac5329287b0b356a4ca67,0x4447d470f669094520000f0100a17d9faa20007ff01943e9909d6642e8247254a88ff641559850478bcc9c9150a425324d5130f89aa400002645f030001323227bebf780c6d003c4d031f9d63d936da8f2594d2d21d2458672692),
  (0x7229444d47212623254c72599a4f3a308,0x80003cd80a164803a04025cc4c04995feb837333e06000279c2566693e660002697d78f9812f9980009da578f981313e8e02485c91f9cca7e8498a4d304519342f000034ce00c5a8c9a2e000009684000d32802de83be9649000004e890fb8989c2ca952be0300014a000026c40000299a2b13138595300000991b6d96977c3c91eb26ea97bb411a5b659dd94f2),
  (0xa145915174b44e244e241b98d9632b298,0x464c00014a000014a000014228580480508d1edd6c42c0240299f158750b00900a2400004c420003a74032c5c9fa4985809009f142956e968cc88589007b301000013a243c41c3d52be0300014a8589007b10100001362000014cd020e1ec8589007af010f9592259e1b528b32162401eac043e54c496786d3e0cc201294900003d280800009f142c9007458058797d0baa57c060002940003d180800009d142c9007448040000284685f42ec0001e840400004d8973c93129f5fec39a33676f9524e9),
  (0x85a4ca9856ac98551172656baa587,0x146780002646c5a5d465800027974e59000279b56976b025b4fd2a707d9980003d740386aaed29a0007ad804ff18b280a529a0007ac8068ec62ca0294cb128a591af938a2500000513649cbbb323b75fbc3f34d6c06ebc651bafddb8ca562f1bccb6b990b01201390c831271824a3260000a2518470938c12),
  (0x2979696b1d4426233765163e12234a898,0x42894ed0acd196000099c1380000d6b803b0330528c9800028940000f8100d04c151a3000052d10003dfc033f37b3648a6275480000a546b32581322432ad4952432ad498800004610341d520000299a100022f8147ec95d4d136840008b6074f45dadb29fae46aa4c919e00009d12234fd54b193000052c67800026c40000299a53f5),
  (0x646e7152654a71468c1d7621292248218,0x4c60a1648038020098300764cce980000ad90b04804478089f05b3e018000ad0000f1700d05394a098d300004c8af411df536674c000056c00002794949efbb19600009a6969d7244f5239000275d38e40009d94ce91265042c04804d42e514a40000536080007ca8050b00900a598328a902ab3d520000296885924023e817e9ce0393574126125d9522950cc904aabb5f018000a57bae0d6132416a692),
  (0x6695646b686b7732852c837cef953f4c8,0x111659d011f35a78c6a2c050a142230000ad91c60c48adccbcfbe7193ab343862b171fc252ec505a9518e9285aa8ed978856eb8ab85de2ba690ce367f65024c4420004828b4e13532fecf646363e2236b445652190b2401c15004000d3a4008540030116805b80226040001e56010000fb500a162401e56019823e0288044c2000044e80a16090089d01000046780cc519600009c8641a0000360600ce021e519600009b8400004dc2000026b04000d8080285809009ac10000139409e8c8c00015b00007d58050b0048054891c0e52ce980000ada4fdfd90b0048056cb53afd09),
  (0x1648f618e915ae32aa2294cb9a9e7,0x530ac062a1b6854800004d8b5c180026c6c607d400038a0a345b51dc9525471dd9a2e4a8e2132f976b3752f4d76c6d2c6888e4e12800002890fb080c99134810de54c31d93d264bb34810d954c0003842303ea23dcecb4),
  (0x28224a8a577b513a2c2c35383c3e0d118,0x876093e920ac127d242a00003e42d4824fa48800009316b860009310000f70a6fd6bd99290800122293d7e5afd1294c400096653c0000a593e2e4292db39a42000493ac24a5a7d791f593618423ca23299d4492591276bf6b7f494bd85d8e25e728ee20cbdf8d411b48caf54b0e653159888b96cd8fa9465811e60),
  (0x21212915151f21508f4a2e72532b33248,0x571bc0c922c6f03243cfedf4459a715045c5421ca9734531c2d09240001cf8121a18e1684a95ae06000a50001ce8100000a66818e1684c00039b0282087c00647b3256ddf14cd7030005128000397022087bcb65b406000a595992b6ec3a610e5a76b290c551251912b9bc1aecf40),
  (0xcad59ada922bb05c9d8b060d4a9f7,0x800070d0100002590f2cc87b2479b128605b1c86b305c09b9dcd445c4e7e1228470000931847f41bc992400002445bfa0de4ca9611c000259762e995c94c970741a85295220e8350a533a1a7463226b8389ee85494e41c4f742a53c4d9c41b572ed68f01874f11839a84db455e8),
  (0x3c3c212b296fe577984e55361e191e148,0x396808ba007db9a795808b9f954efa60b32dd25373bf079c675563bfba5342380004a8d0a000039180e834628470000931000024c400009185ae180024610001c84040000958451a94258000488c84000908527224c364a13c0002599880012e329e000052cac952a07669880012a32b90642a32d70c001262e17fc472214c00038b80882511e682ba51a0ae95b0a149932a8),
  (0x3c3b874b404b404826431c1e1f8d29518,0x146c8617ee2c88896548617ee2c888a84000144d274000144c62c37aeca07f98d2bde07bc2f78820751909bc199a40cd462a518a204ea36855cca333eb856725db6544c8e4c237f58d65d8e32e02abf50458000010540d3f509c11fa887b475d2a33475d42230000ad80002068100002421416c2e524724793a7b30000e5e0290123c3c419),
  (0x4ca4c1d56852688d39a596ad53ac7,0x2188629f32725713ac94d1cb0a49a2df6a94f6da85c4ca23c964a43e214a666b8c0011e3c000040609517b426c4c0011a23aa2f689b13000458d82fe6b19249de13708694a53c0000a596c6507882e730f6b836578cf2b7238bc719888ca4ab8fc908c8c5624348),
  (0x3a150f11186a32296729498625242a518,0x92495f559a9a63340b094b1782ca8570a800004ec2000380c0298f3466b672190d621889978799cf6cfc0300015b000009a84d620409468796524cc80000262121e61116a95f018000a5000013e2000014cd0c222d90bedb9c907d574facc928fa70b254b29e000052d23e9c2c9),
  (0x854d52b53c17427aad32e32aa8a67,0x135c180027c5422cd400038ac02843cd621209b0c3cb9f0667d8795bd0cdaa08e3b7a7e018000ad8000711804c3cade36516a7362c1e9986b8c001150a515200001322a5085753cc5588312630f2b34997da9cc4944a64a9ee92473fb324952c64c00014b4cfecc926d90d61432),
  (0x3c3f7052535259203d489b47816f571b8,0x91a1cbd59653110b597440ee80b15110000e49008cebe4a9fcba6824c891e19853668cbb6c5f7b154819853668cbb6c5f7b184556da6a272057f46f4670829539033e05de6377e37100b78101000001fbc05e0a20000087e05d01ab0800011782d7180022f0400021e81000045b02b110d7180022d06414b2000013c800022b05ae0c001370a8ee1534b5c60008a41800004d425466b62705ae0c001330d0a10e6c209a14),
  (0x52653293696fcd9c9972758d5b1b7,0x4d9544bcacc2a35d264740e712459522854cda140d0a86e8503440000498b5c3000498e850349ae06000a250c309b096d018002951df5e301333c1acd31921d2fb8f1553224456212231140839e9247ab95ec74fe4b70dd357db388db40fa0),
  (0xb8c1d17a6f8ee63a8d0a92864f207,0x2950b00900a5a66538c27fa6d7dd0f6a73c91ae2ef93e951118c117100001210a16048048437242c0240299c578a91a804ec2c090093100000a518a7afc132089e9a659db24130855fc124c7ff740ccd64d44429352458341aadc90a09),
  (0x9f849754752e214f2f2a50775c8330408,0x844600015b0000226140001d5a0121a24a8f1bb3110cd7018002b40007558045dad2849d3088c0002b600004788000ea900a0bb5a438ca7e180008d158ccc506d5e75c06000ad80007528045dad1bb25231998263abcd6f59a0920001d3e0118c76571d94e6642bc44e9ae05667974230000046a0ea769b9322000024216b830004f3860e83e14524d9860009a5feadb7c8a43952780004a8b661800275ee1b7eb56a8119f0a248a3ae4911a59d839e62422),
  (0xd2d55b32460ff44ddd72646513697,0x8cc10001d9a019a24d92a347bcd7e89218cef446d7ea2f8ee90fe2e471298f98c06266a152634607d400004a8a162401e04051a6da8ee4c64a8e3c33ae0300056c8589007fa04c951c4c654aed669916987a236a24a9a236a24c4fd4420dba3ae9000009f16b830004f8d88d2592),
  (0x332e57896cc86d3f3f6241406169ac448,0x13d68eb2c9f4e63a01599dba08f00000206c0767d79a321216048048608001a79801181ca8fdd0b48a1160001362c0823e19110e75e4a11600013220000264400004f8a16024027c5ed37f9e5de222a13600013ca29e32ff955552f98be87d1ac21c03d517c3a6ec9c202eea362160240279f4cf3cfb0922247f020c5a69da718a8e81062d34ed38c642c09009085468aadea628892000012e2c342f914b5010a662a56b81800294000095100000a11a017c8a5a8085331b03983af8ba341ea2),
  (0x78fd62c6accda75ad273360e98b07,0x2187c0ba85775089e5f1ebdce6e4498c3b37bf4164561d6e8f6d2507adf8fa643ca8dadf8fa643ccd539d09f61faf49151608f79764b20784c410fd28000028933a0885a9be61e74110cd17cc75bf20326b90ec42653541c42322c3bc20a0a49eef32d62e72),
  (0x48812c2b2921241d2b2e3f44292b29218,0x1000012283c2840d3a91000004860800009d10000133098093a9b18d12b049a65f5075e326cd874aba98bc2da4907fc32eecd87666d27ba7ed8d593f590bbd13d300001210b07655d20000132285e162e4879ff0c92b33cd3f4afaca854fd2beb30baa4324),
  (0x445186342a562f4a2e2b36262b2c2e358,0x4000089a05c1ebaba4000026a1c620601ac24a0000133080000512000014222fac43dd9844e5ed0cd27990db894bcca44000886047267fcf55a9b21adc4a4d6500000512d76336e3b48cdd8d4075d35cf93d1294a7466ec6774ca9916e0210925bc327add9435c84331d4ce5684cbdfd3000022f04e078),
  (0x4879f2948a532332aa2294cb96477,0x1494140866e2398d488000013a3a2e4ea483b6a1c92e4a8b3132892540f01991a23cac4a9a23cac4d72b3d2c8288c449280000289514d8691955ca390fd4c71c43ed64875ca37d894c880a87a2e84000089e042067a2e8),
  (0x7e9dab77eec53c8f7d2a432b52247,0xcc6613973a6b331a47eff99912a75fb964d6e4a5ac19de154844b71984e54c0300c66b8c00119828984f12835c60008bc179467400014224235caa33a0000a6400002999aa68ec8f6d18d27c993d0e66d0c9b52641db46589725184699525050259),
  (0x58262b29152f545e813a373a373f35378,0x2326bb30004ea9227b02aa643a72e0248670b91136542c2e444d99ab28520fb129d84884000009386c45b9783a4800004f8e30a7ae0eb316fca7440000289800002845d0e628f1616225f51a04c79b218cabbb8999efe220d6396cde7440c675ddc4cc2bc112f3ea34098f05b319d7b0d8a6457256d610deda0c22),
  (0x6d6f991e26231749453f494b9568b35c8,0x9b3300044b033100013cc34024d4d99800224819880009a75c8ab09d7180022504000112820001f1601589565f7accb109a691e39e334952b9e3349b0a0a936660008f413d7fc7ad9980023b0695ff1ec40000e5d8024c149b3300046e0c33fd2d4d99800235075c89689d718002221000044420001eee01589565ed6cc435c60008f10000478c410a1a400002798c9aecc0013cb5c60008d10000468872ff492a326bb30004d2f4f08d2a19),
  (0x52552b502e2d6e58a8a2707a7575291f8,0x135c60008d6050bf980c96d0c0011a40c3beae999665ab499dd9944800114cf7649456d14abae90983ef37c04c0368509ae300047a0b5c6000891016d0a210f00001cdf004a0796852000013e24000009e8400073740100001318260056a49900009d16ccc0011640d27100014cbf512a0899900009b1a4e2000289d2bb73799a100009916d0c0011540bfbeba0dd669900009e5b3300045302fceeec5254c80004d2d9980022881d2a60485947955d8f2cc4184a74),
  (0xa2757b739adb575f83be774a542952558,0x26b8c00111602000088b01c0001d0d004878d19ad9ae30004448080002224046b10c44c64d7660009b100001362b10f2e7ed9d71800221404000110a031ac41093ae3000441808000220c060001d050046b10204ca940000ad8d2726bbcc0015b464d7660009a400004d3110f2845d9a38c0011f0cb54ea122953000023a16b8c0011f40b5652c6b8c0011ec0d000039fa00883cc2d2d51335c60008f204000028c400073ec0100000a711a26a513410000a56d0c0011dc0bfbeaf513668900022a1457fc51929ae30004730231f705a1936d4c05bd4cd718002378142fe61425b4300046d02fcfaba6a99),
  (0x2a14181f7a24292a51262e5246ab9be08,0x788a6c718ccda144fcd0a4468b9da910b0048055349c40005334d6d43e274952ca665064a9540b3223447428952a16012014b4d11d0a26d90857bb241bfe27bb3a600036230025a00d9eba0a6026022804333d74200004620b5c6000891016b8c001186028935082a64400008bc1000044780980000230404d35082a64800011682d71800223406326bb30004c42d7180022fc04f23090e952),
  (0xa1d829562f6d4f2b331e6247822919268,0x294f0000299c000085c1610b1200f07802a50b4b529e00005120000144800042a0c000014228589007834012a4d83123effbd0899910b1200f04802a0183049ef3bb3c3e54d29e00005128000106825fcc244a54c0000a51e7fde840ccfb6df0a63275cbcc32707f3308ecaa4000026450b01201322f172f50b0048056c76d43b26690000878642c4803fdc0285253f7499376a38b634df49bd24488d3892),
  (0x2729212b29294e788057785a5c5836368,0x1345364d66457296cb05355d0881297a47d27e33af1846b6a9b20543d174400004ae09c097627049000012a82858048050c2606bb13825088c0002b60000131828420611df193321600900adc1a4d2df8ea6111800056c000027e141a4cf145aa68200049a08fd4f9a3e6f39844600015b2222933c5126990b0048056c5e6bece1d3996759dda6697e4e6320086c1211),
  (0x2c5b41430a4a854948482943284b4a268,0x8a01b2887488000762c0118b98db4a27c946b72e88d8bb7c6219cba11fbc6e738a33c5435c30004820a1d329000009b142c04804d8b5c30004bc274ca9d3000015b221a8c46c85802402b5ab18504ce980000ad9aaf87e4afc3e1ef8666b860009285ebcba5942335e5d5120000146335b11549a4000052afc8fa316665b88ddd92),
  (0x2629131e1b469383b75c2f5f3a30303a8,0x8661b282487df5ee6bb36a852668c1daa68c1db423800049c2e018d4508b5c85ed201250b5c858d2012509bd4a624a1130000a670000767c01a1e2aea5216508980005120000144c0003b3a0080000518899d19819a768300049c2fb38faeb143e6c17efb7fb694da0c001230c6ce3ebae1a7979a8e6ddd50444619bf7da3d94a36aab57b40e59684cf7eca1511),
  (0xa48024332445472919414a29212b291e8,0xa31844600015b00001258285848041b80e2854d5da110000249050b090083501485b51589725426dd99f8652b6a0a92a4a8049b3426c0002795e8c0fa84d80004d36b944792332aee4a99b8d52a400002747222307ea6c600000a244edd8c975789e532cc223b124a9b789e490ca92c5d37ca645e0574),
  (0x24951e6fa5775047457b4a56481e55968,0x1c35e55866111800056c85848042a8080007ab4010a22faeacc224d089800053380003bce00b0f2c6a844c00028900000a260001de500400002844670fec28600014ada0c00127c0bfd091d89a4e42c6900971464249a9880012a2b7b57ca13422600014ce12647aa1430000a25b4180024b8187a0ecd930a1800052f903ccc0cd2721634804928a588a325310002557a44c647b3440da14508b00009a85412046685284580004cc200002661000013383468940112),
  (0xabca486e4370434752619c516e8472208,0xb186b90b1a4025c50b090087701506ee4353bf4b0c54480000508b5c858d2012a285848043a80c1f54053ce70fe289f250dbd55a05114b8c858480438808890924ee14875451286deaad154115c66b90b1a402491121249db0bf6a88a50dbd55a18b0ab8cd035c30004bb028988000092c10000246c04f2000024905ae180025b81503d088c0002b646b8600096a0400077e401210398b35c30004b303460d164d844600015b35c30004b1023455769450b090085d010000f5a803115675026111800056cd70c0012b40e0d112d9d59c349),
  (0x4ac5903e45441e202942514c204248248,0x2c3042c02402861d52aa536bb180028994daec6000a086536b90bc6900a0869aa60eca6d763000538ca6d72178d2014e36da6104d08980005339aa150a1800051323d4c0d850c000297db767099f9c0e6ad71aa4251655724033422600014e3c6a45490a18000528908f52f361430000a31cf7374426f6df2b27813002332651b119a1430000a275b76609b2c5bfd19),
  (0x2d9e8d63e39208c6ba22bdd92ee2726c8f1f9,0x1494ee592d3e719852a946120003522980456b14861712cd5f41c24c26d9087c49c790d8fbeba42436a60012f000a58040006ea200445000000d25a002b012162401f05004000d25600305000d0a0456000006e9a004ae0043d0a08000205201000374b00285848040a402000102a802da14223e07202d80436851000012cb5c30004ba0b5c300049b80b5c858d2012e82d70c0012b202c468520000249000025b0400009350142c090096c10000255c04da152ad70c0012c82d70c00126602d721634804b20b5c30004aa80ccea71d24d7021604804ae0d300f135c30004aa0b5c858d2012a82d70c0012a202f2844c000289461c11b4a708b5dec0014b29b5d8c0014b29b5d8c00142329b5d8c001450ca6d72178d201450d1f),
  (0x2e262a702b4b373a151a2c62812e2b358,0x3020d5f1a5cd298e4ea4924bf4cdad951000029693c0000a5948d0d2e6cd36d5beb6d28000dd08c09a7b2c5732ad01b8be35c4443a05079917b31a432852cc3d150a98774e496464f8780009b19dc3567699548c9f0f8000a2400004c8cbb4ac6aaa664414228379af08ef112a5a442ed2b38469),
  (0x6ae932b68ddd0e24449bd87e21ab7,0x48db9c81d7e1ca5ee4cf4d2008118539fbb64260281587a44df44001843724ed45d7ca2042211981866731c0c6980873026dc1684c28c00023616e9651460001190b138b3d28c00022e183e51f000132360a5764a000356088fc3700ccadaf2f4f69),
  (0x9aaaeec2e55f9abaee560de66,0x49965fc04964c73bcfd942ed69703e918ccc8274be674e6ad75214a91cd5aea42983a28479456689171bc10928ec78b98d942ff7e7c7e9598549abf4e69dd413102eea10000224454c5a23da94f224),
  (0x4c444d4c0d1b351c1e27932937662e1a8,0x1e7412075846ff22c918bda59a985496d1c4a264a72ff0c60123c9152925397f8630091e48c302781730400010682104c21012ea23dcb9f488b118bd253a600002b64000046420000498c04951ca9645daf39bd531508bb59c38fa6000044c20000493318e2e1b325d9e1a52c4a6163e68),
  (0x4cc171532652ae4cb8a264ecabcd7,0x108faac42ccf16d1be24f48c0412308ef3481509d20545389ed2410d9ca24ed029749874c30d851064d943f513594ccd504beec8a121322ec8a12221e60651ee649cf180013cb967f3a530a5000009a4dacba93a139),
  (0xe14d51293e4a2e444d48202a291937218,0x400004ac200002645cf180013220001e48100008541000013e260db6a746000362808a743713cf1800134cf104bca4191435618714c0001e081c3bf4e935f8001ff053e3290944d6f9cdf1d339e3000279c1bdce93a63000269747c63a12e98c0009d92a87b4198c23ae2499db9e620ca8d6e7988333a4228800021213c50e937c6ae12),
  (0x18252e1926231818294f2a292d314b9b8,0x8df6f49c403d9c932d70936f7d31df67498601eca4a9201eca4cda11457143a493a1b39a4a53c0000a593929bb72ccaf0d9c8364aff3c34fe9ba02495f8904d0321257e242f000004560c1257e24400004b42c0000796040002170441c5f58f7464),
  (0xa58de3a58d5e3c7c3c926e1ca2ad7,0x120000122272571d5827952b9e60004b2670b2ab16e11196e87e235bd8222a450fc46b7b0446336aa73cd2281d1d5ad2f1c94e50fc464f0804518c7447e96f1c62f1d826e008217a8ccf0a41e26041e6a549cf18001322e78c0009f172864ba9185cf180013c800009e615da2326000013622292c3032bab849d33e9),
  (0x78ea7798513643262b331a264529254e8,0xa11c000254685000004660e83849a8a11c00024c400009310000246173cc00091840001188200004ac2356dd2910001210c258000488a4e3e28a094c800097184f000096653c0000a5959271c28cd09e000124cad7a9eb8ca562afdfb00629800011382202a6fd1225b10492539af8049521cbb4c5925ef32a98344e9804f0490000236118ee0ebb29b81ed174cd43cd461a273cc00093172bcc2324),
  (0x6ee9bc39ed5e3a4ec5a4674ddfb77,0x25637e9cb19911382454775a318632aedddc20dd089d6ccaddb22c55a28c00069f80443a26136a4a121f5774fe795356fbf35040888a91031366547a63586ba483228587070e794965dde2d12f8e544c396642e2dd7408b8cc235f1a9f4634b585fe1f9e08952095188d2f9798d50000041b0230),
  (0x9ab902a64a68f4f53ebd960d586f7,0x29c00009a63311a8d3650b7fa6331f4de1e23924749e0335a4be9ad5d8a6fcc70329767a2d0000024506c170fe2c967000008c4100035640220b87f16539e0c000ada080005130d00934f034d040002975b2d0143579a53c0000a250443604f5a52a6000052aed2991b1bdf99baf49a5ae725630315f9a608c844931eb6c952ca7800014a000014cd131eb6c9),
  (0x1c7187161619163c192342446940291d8,0x985084c800004c8c254000264400004cc3342450000ad9cf060005528000048e08cf554f37453b0d98954a482a95410000a56d9fefb27143a3cb10a693425400026c5891ea4909d0000991858f552c24a00014b09d00009e6963d684e80004d362fae9da55d021b363b58f4),
  (0x9b2b6533cfb730c1154eb4b3e1a97,0x1428a000144c359da049851400029749a7a6d660000f2500800009e8641ab05e4a13a00013b2d425635e94dc4a3da910000027464525d4e980000ad80000299464b40261344d23f79e033e3201000025b06423f50f033000009f19086ce2125e828800ccc0001e2601000025505890a0934923df37c95100002965eda32d1ca9800004d22be535b64e86ad5fde9),
  (0x23411f3d3a8e4f804d2423772c2629458,0x28f0064c048e000003a3403302ea018b0400010e6026401c28c000008710138a12a00013f0f85c000008950100036f402328494000284483064ae5424a00014c8000053300000504329fbec28a000144ccd6768627481757866c623b63d513000079980400004d60c859da289a511ec83a598f5ab068487a53f54833424a00014ce476b5a),
  (0x32991983a995a92860caa9e999a47,0x8ef93a4b8fcd912548fcd91261d08a287c50e9464479dc94712aec34d917fbf31274dc1284de0944f89fd249b86ce59294f0000296524a6edbb33c36720590e63283f0917992a21c900),
  (0x7ec1b63caedfb68120bb13d65edb7,0xa64091529cc252630c9bddac8a913030d604589725089800051282419d1f013e22850c00029611e010afbf6b318c31acd146deea624581bfe75f533463115e90c9c3a22439b16fe16c6a03132bc9a9db117aa7238da0cf084000011b0bc4430d4a935c83ad21ae02796284dba800004d26b11124eb9075a435c04ed03f36589),
  (0x6b19262f2e2053212e1c418047243a2b8,0x35c83ad235c048c22eb1066d6fcc2aa7a21dcd06464876508ea0ca4b17cf8ec69cc4154c744d720eb48d7012c954c7483fb2f490ed0e05258530815551112100025c611554800004f308b00009e6420004a8c8b77a9a00009a6a4b6a159324a95edb348400096670e5a4dd8f09ecb2),
  (0x7827a78792409034763a89448274daba022b9,0x1422d720eb4ed7012a2d720eb48d7012a2000049c2d720eb48d7012982c5942380004988000126200004942800004a209b95422d720eb4ed701222d720eb48d701222000048c329b5c83ad38d7014ad720eb48d701278268686c00004842d720eb48d7012682616b6a420004b8cc7588f225c3d0d356660c2a8800009116b9075a46b80914151855200002596b9075a46b8090c130c07540562474910f3f4699a85068685100001262d720eb48d701262000048c22e86d892844c00028946b9075a46b809110000252115ec34ab2845ae41d6936b80a56b9075a41ae02940000965ae41d691ae024e114b5be2e74c712b894652),
  (0xd13783c7eb184d74d5bbf2a653e77,0x26b9075a46b809316a76989e992400002444e7c7b5bca54ad720eb48d7012c9ab462be2d733ecdf0f36e05044fd18b7daa4ce08c66aa5685eb22c2f81bdeaa9200001349bccaa9fbee4bb37f4c7304b08cf9a386d1a0f9296a34d966ff1130c66067b4e26d31860a04cd828264071c2e8508e00012e3c48540c31716048),
  (0x6ac583f4eb6435b2c18377e5502d7,0x29bfa5dadacc467b7bdd31bf490d6a089a13e4f8ded1dbc34d0cc66ab076e484419d54b532200002592f0953382925cc2df50e9ce549480012b2cad58db68c119fc7e6839b489f47a24347e4857709198a3c44a8ded4cfce7390c6131413e3b37a150e31be0648),
  (0x6a39141e593d231961292264518a5d3c8,0x400010d8200008a85e21edcb6330c822a83d8b429acc28886198526b9075a435c04f2c509735000009a4d621e09a17e17b131b4a74800020b04000114c03f0bc492ec13293366507145509ae41d6935c044c2d50c85c489800004442622db362d2400002645ae41d6935c04789bd2ff0ed9e5f00c00056c26fefe2cfb11183c0e8affaef331),
  (0xf0e1e3936175321612393212e2226218,0x8e012c05a80c3812a000007e604e09a00000fc408c2b07dc400004a42f830001290dc92861bc552b5c83ad20d701462c5434f6420c512d6b9075a41ae0295ae41d6906b80a64d4ec5c98c2d9c893f5506b7e55323144ffd529ac58d93185b3692),
  (0x529532e328152e2a9d5c866c18357,0x1fa337459b30eaea83249618116cc86adb6eb306986b3b444c98d124ce9d8ed364757ebdff1f4cd9d42198c13924581b939e164800004d2263ddb91d27c9be35c7cff3276dfd47d1493dd1a82fa4e42cc7940d79411),
  (0x2479f29489132332991c4c5114aa7,0x4e0f1708950a40000274489154b522ada01e49b2c44b559b1fab4559a161b1104a961b1104d3761d28586c4692a586c4693180001a5201197551000012108001a4e0160e811a48000026443c232891eb6602da66394f7328b2),
  (0x346d4669acd63074b18b56ad54317,0x245cea09c779a17120371491000012a20001ea1c2f84fd1b24000026919b06f280f49da7104ed907cc5fde199cd242ad32b668792634ef7d601822325c8c8319910cc1a4c97ca48f2adacdbf9392ac6e2a0bedc4600034702b1a81324480c2414c0f38cb3d90),
  (0xe563f3774bddba56d1bbf56d1e3a7,0x4c00001210800012908747f0725492000009917ab6868f6dde54af80c00052800009e6896d0d1edbbcca419cd21ffc2230dbffd3f2e64c6b0aead57cf24aeb920f3948222a357241e72904461f8461f6a44fb09a6c0f3724ab91be3425c225a87577db0b992630fc208715227d84d34c34b927bae46f8a80d089c652c0cccb8831),
  (0x52790a6535a453f2994a054a4a287,0x3a20dc844a67cbe1b4a4455709424a8ca432aed633d1698000d95008000226108aa28cb00004d8b033d8d248cf00004c8be3e224c952be0300014b19e00009e64aa1aef6698024c4b237f83748b4d57d4a1243f0c18c76546c30631d9830508c2c221828),
  (0x222c2f3b30353d335f69a664292a51268,0x111258f24526e3b8b63248f82b7dfa52a55bc0afd7208f33d7057854ce42cc17f02d3c118000db300c40c385a000008bc1188c0000daf00800022d044e29210000026210000252188807daa58ce80002940000299000013e2000049c34100fb64000013a2000049421f29f24a6e097d9db32463c1124952c67400014b48f04492619061d432),
  (0x9cb97d756bb2d3a26944569718357,0x9f0001e6c04d3dc90ec8e6b7517d7a991ee9ed4d3654af80c00052d1a9ed4d366773f2afba90c01504a05f3000078f01000044208ad92b24a70001e3405d681e7776538000f16034aa079ddd98693542a0409d7922000024c4ae49a14c9246dcb5b59fa54b19d000052d2ae5adacfd31df75f415be5248b134799311),
  (0x21262e6753511a21967b53333c4497768,0x42d89349211f23ef324d99613ad6a60000f6a02000088e045b12412538000f66023b41384a329c0007b101a5504e128cc2acad119a316249f018000a2500003d580800023d0453b3d9ecbe8300014b48000f5202ab248aedeb4cf8000f4e022e5ae7745238b53d63c1e730001bce011945510001bca013039ec693e03000144a000079f0100004620901e11344be8300014b48000f3a023cf0b75659),
  (0x48246b3526262e6d6da251316676262e8,0xa200005134f51163c9cfbbf0c1980003eb8080002348140d5eab2522274f04cda998e9a6c464a51ebfba1952b609dcfaa6000083301000044503e0b039451000012d08001a0f00441c24a514b000009584000d06802000027c400004d42a01b6a450400004cc30a2557134af6fa80bd59800009041000013e281e11d24be08080002298100000a50d980be59953dec4ec8eed9ba68ca9),
  (0x8771682449784c5a46314269412913238,0x1000009e84000d1f80280000142323245f6761000347a00c000014c9920d11329b00002b60000139089209112db34149b34a78000142241827ba94d800015b24a9800014cbf512ed499530000289d2613e859fda0200008fe0446c2bce66000025e13b7c43f1296868df10fc4c800004ac2f704b354af80c0005280001290d1c12cd800009385be06b891c47d4a7366098a58c1762fa),
  (0x4626313c47272c353a2338566992ce6e8,0x200034be009c73b0248540ded2ca14406f477cd30001a10801135410001a570045b3dd24231adc716441eeb81af525136d800ed53c9729b77c9125111af2b3c901038032b959e4816b000001e0a01a72b3c905d800006a4804a80749addb5a42a80000219c0400011e40be029e0bd38323c88000094c100008650100004770210000012740b8a399d9701112000024d8161c031ab5acd623e62),
  (0x6ac1d2c6acca337b1132342ad99f7,0x153a066a5b74230cf76d9d97e47afe085fd96b88cdb79bfae524eb9eedd6dfdca959eedd6dfdcd60b0508001c505970b884000e183661458000686a0047019a4fcd62d8254cd62d8263877fa492ad7c41b8c9e72e850e9a3ccfb6ac68),
  (0x428cca646650c862ad7158f6bb797,0x41efedc4a7a455264c0b57d27d69b1192a569b11932233a8960752124800010f09a802975952a9247e283a6174ded616907e8691e92f344d508000d43802a24ef0915108001d90471f3a99a8d24000026c610003ae0e4cfef06af3e5f11400056c00010e269d0ab9069b11),
  (0x5278dec83bd0a93c85224f9b949d7,0x3346b9d8c66858027aa58027b3e5200026c58000080e0440a629200000991927d0faf92400052be520002797daeac29327396e12848a177eecd0ac8269587f6d1232540b19988e204d54800004f308b00009e400004e898285a844600015b0001a3680114e7fa25ea096c40b361aacf4),
  (0x5052523a2b2b2e2860884576b7a350748,0x519600009912061df412519e00009e572be20c76519e00009a697eff23074badc51e149856232b7f55831927ce37fb1e92c6680c577f332b70aa4810001ba20174063b59a319a410a00001b9e01000083605b6d57847b22215c121457ee7223988840000d64802102cf8132c08b335127c9200028c58000082a0400004fc25d7f1ae48e39777142230000ad9f448000a114674eb76abbce0a59791667efb874d80cbe11ab1844600015b74f861e5f868b264fb1),
  (0xaf892659ab90a660b8d2656b8c9a7,0x20000f7820006bfc01d038400008d84c0000d3140089251110b7e669000009e611600013cd88ad112844600015b092a331ccc1ddac672c535c762424863c6b06ca78a20b3a1fa45356ae16839852f1a25cb6112249971d2071652d7fbd225b4c7cc142768268),
  (0x5e252419231927999e3a3035272b2e5e8,0x464c00014c800005335aa31b49dc8f14972a844c99ac4dad0c5c9d889956114545c7e5024800004d88000782070000d8880233c4c0124694c880007fc100000a24000d8780319d08fee86f2cb10a61e53e288c7625a84e679088530f29f844630658cdb24e90658cdb265ba4a1e6ba60000f8820006c0401199aa0),
  (0x7e80f1d3c48d932d14ec442909c77,0x4e980000ad84e01da512f289d730fb26799bb7a683bda4c13153f24576324a4824952908000052cc48f2d90299ed520000295d69a0ac4c9efcb249c7d471e66060a5193000050890ca60a),
  (0x2148141e5d5823192124494758afe67e8,0x8c2faac9510000957682849dacd6114443b4229000009e5cf180013ce8bd5af0a020006d540195b516899bb5833136dd434a447498918a6cc82cc0003bf8096025d6e8284000efa02ca5d6e85304200077b01b4df0bf64519600009a85400003f5020006d1401181854df0bf64a32c00013308000099840003f303c0001b4300400004c209b922b2a94a000013f0900006a120044e3204c7439),
  (0xc797ab04ab95a93c7b0c5909921e7,0x20000f5e020006dfc01102bb573c180015b0000426090339df6621800002944000d50c008a27651339cd0b122952afade92599586144e8626787d6d438ca9a16371fa694883fa967f46260000f36020006dac0160bda939e1800144a0803baea06000529f4ec5c49929de4e848c513b8f669475ff4),
  (0x1818602f264a2b1e674c242629625a808,0x2663052e3182b9e0c000ad8000208811512364226ad43264ca4cd706b300002221189108954cce321b2789976a7c92673c3000299c000080a04350ad750300028999a74cbc4e78e5f66ccfab4abd25352977465980003da808001b85004693542482100038dc023d0275e488000091c184000e3500b83423a350da4),
  (0x2e21302e1a2c2c5d5a5e355d82353f148,0x98ce0d848ee698c7b8492ef49e2acaa54ae93c55954c0b57d11eb73f896c9315b9fc4b654200073280522ee7dda46e9844600015b078909c1ed6e68c000e6100b262426df64797622d47825408c908001cba018b6ea6a4e74a1130000a58c000e5b00c25cb5fdda7b9a0d6e3f61ebb93ac2d03c89386b3189828),
  (0x148a44c33a2104d2472392c6e2422098662b9,0x164b279ace99258deeef4c31d0a3864fafe6f5a21be672c000f0700c658001e0e0184b0003c1c02f9600078380648001e0e016cb0003c1c0355cc8095ef920000f0500f813551422c00026c58000359b0020d54a13600013227cec03509b00009e6d71d8826000024e180951ced8cc9422fcdee9de9a86476134800004d8e485f58129c7e877566799c8e5f910cc3984a7d5b2),
  (0x292921263b2248212920418b5729932f8,0x360895534d3abb9468fa99bbb93894a289bb4b325c08adcd36c8a64797f83ae78600052b956177498bba0dc90cc3beb366670674c522000004d42f16cb5cf0600056c000103e020000494236d4222689844600015b1929fa02c8bb54f6f2a673c300028448000081901000025c4c46bf0948eaf13beed9),
  (0x719683c0adc85f6357625761593651408,0x20001da601000364200d500c7d9410000ed10099000006c7c0100008530170dce840001e9601000341b002381d80c50dce880003d2402d00001a0c801000024281000025c812af18a249cf0c000a184c0000213404000090604601a7bb50d942230000ad98000025a8100000a04100035dd0021248d8ad34c9400000538b0c9a797a2d39e7860005288d4ed0d935318230000051897e713435100479e0c000ae5c9f9c4d0d3bb1190000029979934f2f315f3cf0c000a246a7686c9a70311da383800294a4d3cbcc95ccc39dcf992d8a5000005089da9fc0f0b39925a846c50404911),
  (0x4360494d4d50414e4e5b825d5c3523418,0x2a0da1e90c758c288400008b1406d0f4863ac6144436b31c8cbf2221071244ae08a82886ee9124538c3a097a64b1c910b1758c3a156d83793414b18aa57e5fc94a5b884ea3183866430585bb115182bdcb9be140757a24903545570dcc5273dd67e2f80c00052bcca6c7b6aaf03205e0530866334c1091685861b7c910841de08efc43435baea1be8c349c0012800b00b5c0157010000ed500a8805c0),
  (0x32991b64ca99b05c7dfac737dbbf7,0x12abc7496a089f24a92089f24c00008d189955122e3de3924931e3b2664ff819406cd5e678e73909ab4a81ce7213569b87894a10000234440945922110e5b6c292480b7262e0fbe5f018000a579a14ccd34d3c46122100b7900112c3e677457a69f31),
  (0x32cd4f73b0d0a43c6cca33d15ea97,0x4703262000024505c26494082d5e2a95f018000a317c0600029c56e9356c8a298ebe0300014aabb85e4c2189ea48bffd30366938a3faa38a3fb28a3ba5aaee0d93110528a4f8180009e5ee1e4ea0000134ab163a92b71a094999),
  (0x5cad9a756d59a258ad8352cb164d7,0x3ed929e1d5d30cf6301d349124e93ba8b5cc1c42300649580b1764a5515d38dcee3f983ba71b1d6bf328da6d244faf2e52c324f9bb3989d2a5da68a5cfb914ef378844a08cd65010f91b864c813b2baf0ba415401801ffdfeacab110),
  (0x442b303740404e47485b151a4a272abb8,0x3930e4ac5d96b6428c37df8db3208618376d5b90834ac35878611141d10b900bd25189399df4e46b14394523e39e6dbed0c0090b8c94b355c29500059918d72f1cc18ca918b71800071c13a4500d120231811e2a09f5c54242c90070417036a2e8a85661524963b70002d9502000289a44a0002890001d613a4500df40cf119fb1cd9),
  (0x9d262e21266a3029496b946e35379a458,0xa400009e400004f329c22e7fe00052c8d1725ecc70d4f53648d346084974d31f9089297e9f9c32f8000fc80007e6443b6cce343a678134f54b1e4db66634ad30c085890078c199d4090b1200f0820003870220b19d4100007f850b2401c28142c24021c50b0ddd92121612010a200010a2659b4450a450d6b10afaa392d695300df241142c4803dc20003ba0c00010c88cbf0bb8b5246330e1c9620b8fbaf51),
  (0x5da532342ad49b58b1ab36e652497,0xb5435637d34cf86000234400011a38f0ca189235f0bb2b29ea2139931c327e24876a02e37654aa80b8dd9a4795a10e53b755d9118789e0074922d5c69cb35f2a555c69cb35f33e0003e431d94264765130cbbf5694e00004c8a486c8b12),
  (0x22635f9c4c2969522e2b2e1d4399f0518,0x138640c98400008a85f0c00046e0b2cba88000113080002350489c05e9000022217c300011983193e1e000279905213250b0048056c6341916322c99298da980001162f8600022d0661dcb124858048051286fcfc8c643d343fdf094c36cdf1b5528892a4c2b7a69090ea13e180008b865989a27c30001150800022a10000fb824708787750493e180008984000113080007d41000013ca160240279000013a2ebe2087650b0048056c686ac948e9),
  (0x992aa5470fa1c8993684ba1215797,0x28c9263fb739b565a2462b2941731af8873ac4a1b726d2b78115b7405a2a31b93695bc08adba02d197fd2cc31be6208f2ffa598637cc4261581465790b3d444e9b5c74fa373afee258aba9f12534535b39142113693a5794a710ac56a113693b0d54955eec6683b9d2aecc34692b1223e6559e4ef4f5afc58c859200e3e027c04c04a81b80898100007a6040003f5028589007ea0660),
  (0x350a6ab5c995322aaa9d2bfee5c47,0x13b51744400007f1187852494c20004f2e941a53ab285fa25d98d232d3ea63b1ccbfa88f2c919faa5eee937a177eb197f3129409c0822484828200041423aac22673485040008186ec51d5cf79100004042c3ca4121e211111240000871000013221b301bae99943152b051d76a090be10519bc2e284f410364a2),
  (0x5cb90ab66652ac6969733b2ad9997,0x984f2e0574e5de3a233b4a9854b98124d956b3d5b25fcb8963b6873163e6893d4b8612443c7159ad9491376b386774c2230000ad82c66542f2a72719950ba97cc9179a08dc7d2844c0002960aed2da7f75ccf9a08dea5253bb4b69ffff32f7150),
  (0x4014212b2b3433271f256f8d4f5430408,0x7448ed545875cc318e8a09c7d2e484ba879b9cc8a8773c0f5490dd6fd3e1aee542d6fd3e1aee60c095a5a048d5a5a09a0656968400008ac10000fe82e0e113ffa48800011483c00007ec1000024a10d2089ab248000048c22bf582ccd2a0200052cad07bf74437984fce098c4f292126e16a4f26111),
  (0x42ad7b07c64cab96d5a3a6acd32f7,0x1115312488f3cb32e8c93be6ec845f4a7985273b27e6e6244c80a5c7e518738a855a8ba2e16e1e149244000009d136e85c5b2a66153cb06c74d22c17b19227cc14e0a0ecafca231e619cd9adff2a4619cd9adff32fea23d3248f3f54bde52),
  (0x77776e840a97268cbaa2a64752a97,0x200004560f01914400010040e000012a232b4d29840009a6700010f82f8f4718253080013b380008741a47a38c1314fe26491fb6d39d59315fce5f98d318244e574400004842c176b1049244b7213a99422600014b0364a891b94c67d00e46a432ebbf864e3cc8b664d27711c3a25292aeba599),
  (0x31353c2e539b607a432b302f364325418,0x9621d8bc69524db41376504dca93b842b1d70f84565a803c72b99f0c000458b067dac23213e0d7217e9008916b90b34804489ca74aae3f227c700011cba850c3d1a671127c9ae42fd20114b5bd9345fcbc486244c368a5333f128a335663e2ba425aab31f15d2277c49cb77f24542caf1fa5444851f325e363f9e5461c0479141000040502d036450),
  (0x5b79b9761e7d441e18221821262f23148,0x4f8300012f0800012f0a84c800004cc28000089c1000086c121e34c42000014af80c00052800022504000219040000299a0e000013e2000088c1000085c14100aa5132bf600001362f80c0005338000109820fd5f418000a267498ddb2813e24c18f7d0cad7fa932e4829489588128c952efc66a576bfeba54c9dadb9c9a4ba8),
  (0xa9662e6f4e252d25303321252b4515458,0x9f100000a57c0600029400020e8100000a6680a41ec0000274400020d814054a0324a5209aa4894cf80c0005128000105c081592492fa0c00052a63b6870866064f19d6432ae69b1d2991bc21992519d2652c8694ae6192910679b75c8a244fdd7228927d2648de2940302b18ce0cafa0e6681613e0c0004820840898),
  (0xd93172b5295329349934c28820f37,0x800004d8be0300014ce086cd612f8060002b60f12b9ad97992b55722a67ac35f69990b2854198a64f8dde6493c78b94990bb5b9b22a695bae88f31c7349238f189632a10002351678709eea996650ac11b3288c000009485f107a4000026214000083e0487886cd792),
  (0x356682299b76769a20302e202a2e213f8,0x13222fdc00d769800009584000206c07203699d20000252100008190100001348747191279784c5e2cd196000099121f0300013e3c000040a808d9934a33c00013cbe66000274531d1bfa4a33c000134be6600026c692a481659a4d0b348044f0349a1669008ac174bf55649ea6af29a89245e0e7e3f14a95c1cfc7e298bbaea249ddd8c3b0c942feb74a529941118d44000048c344e2034),
  (0x98889221170a8b44d45a89cd3b6f9e8ee569,0x203ea4926f96b5193000052c659e60499ba0fd49225b27a5945302802260a04c40000078180574fcba6411605e02174a8996879080001124080002368168159a9ff039f03113e06000262110000044702e05e0007438ac958e25193000051284000012482000105202000026a1787a67ce195b642d245193000052800005280000532f80c000532000048e0800041380800009986807a67ce195b642d24647c0600028900002450400020940400004c421b454931c5c1dfb1b14c80011f83188950143d8a93d2a83a34c80011e830ada2a48f4f54683dd8a818bdf78d6912154837d1),
  (0x487feb59e956ab90bdfaf74997b37,0x8f0da8599a8056969620eb4ae01a9700400004d887313592a26987fae0f2cd01000294f275de1d42989e6df4991fa9822faaa6a1208350924000026c70b47580d9522a769376e982782cf0eac8526322cc545e5949d6e2f8940e561181077a21923d98bcc72a93be5df9c77179),
  (0x331b20226a364e3c3a30423239413fab8,0x41c66697f41735d796821d6bcb42b1b8b448b83a4500d13e0039007f5194192211a65fe1c95280000299d95e70bc8ae694b844f569bf84616e113d57ac111b4df75b95f729d42b82ffde9b5846a141cbddc7a4b116dbfd5444b95135b89c40614a8455646ccb0c530318c00002693a4500d4e802000026305c24b8bd9c4a222),
  (0x3e99530baad99b830632e34855ab7,0x9125b6d10ee3607125831e2b6d6531496301c9d3080008585edfcf75b2d751187398b6fba4894d5a978fde6608fa8512000448ba5415a28900023998e0c44900002294ac363a55937550b0336d34a1f684c3ee112246e764cfb24f9afb92d52),
  (0x1e4870607f4d4b7043378e4b2c31353a8,0x16d43a260000f1202d006a87425041d695c035ee00e81a22c5eb22908001230d11ba82160b7392c908001210800009b1b6a4743a358114b8c851981e87c7b18c694f30e57e715804028c748a01aed00582048f5ef08793122bef10903ced4951acca17a73cb089000012a2748a01ae700622034545a4a9b314aa53eefbeea82f6b5194abf0c37488f12afc30dd24ebb801223afc8eee4c11545ef11),
  (0x89234724194724181d332421291418198,0x2844600015a000088c100000a114a19e7bb1549b4426536000056c2935ea487fe305ecc6164ea111800056c29d30248826bbb6cc78cca5922e66a221866da87848929fc5ccc222fd8498de27655b3364510eb22958b95a),
  (0x70864a050752a65264ea552c64cd7,0x200002461604a524890b1b5089800052c0d8adc8987fc4b921919f62c19912741a4ee1f2ec4a72ae2f499b7fc636794c28d3a23ca34e93b87d1f92949571936cc102d86a3512230000025e161a8d4490000098858368d1e632),
  (0x74692444cd6aae42c17106a992207,0x647f3c9f55038464a2f68a844517b4b000004d8c87d1a128c94fe20665445da8ead7d31d22806d3c0118e1f26b24392c41673a6949a7c4942f324879ca54ae6490f394c40c400004b236c6d27c7c5c09292a87775994122528),
  (0x4825235f536d762b353e2b832e277a7a8,0x220c06000025953fb7675a6c5912c17327526d041d695c036ea00c40515452100025613065b32e324a420004a42c000009886accb8c94e980000ad80000938510a479b67b32bb196f15a6898dd012098532282312492ae33cce8e8bf60328e914036ca00800012140b85f4977be523299343851cd5c5b0d864800009584e914036be00b038b61b0ca000025213a4500dae802245b623fa9),
  (0x9e497b2c6d1b443a68192318262a135a8,0x10000e4d802700000795804e914034c3800f600c508b00009a8542c11b284580004cc2000026616000004e43b4c429946682c22c00027c611180005530b5263676a4e6fc3000112e032a4d6c0000264523285508b00009e61130000a585a639b465a5a44b0dbf1322d4a931c4aca493621f1714336a052000044280800012228540a),
  (0xc8e932f5c4cf264ca9a337cf24ed7,0x40001062000026915c250ce949e50be8de6614230fea682b25033f55023d2a367eaa047a6665049466ba12d8b8602443fa44acc91aaed13ea9532ec1ced24bcbcdd839c49b3994600b45df2bd20231004a2ef95e902ce01973c3022e2c441250000010ca03610a43dbd9b310),
  (0x6cf982f6cf90ab62d5d3b83063f87,0x4576fb3a995844b1e1f831b898e98cb659a7862a44f08c7d126e49a861785c660892439ff3d77467318a7ab64843e444d3ec898a1cc1ca5d24b9a0826e1dbc916cbabac18dd119cfc000828540c13a18001030ba83509d0c0008086b55f4400010e243cc3c3b249cfc00085173c60004f2e36e85ceb2),
  (0xa037a3194d491926235445626b6b35438,0x8c8c00015b39e300027973d8001130a3c58b4fc98886463439113326b9c0011e316b9c0011e2e7b00023c446871f0665a5ee939ec0008b148848fd12e7b000224682123f44cb4bad274848fb92a4848fb930000e1c0800040a08e8a1084600070a05dba288000097121f000383027891d29840009e6700004a89e414a6494c20004d33800024c692ab93d5991192955d4c2cd18001db06c623924),
  (0x433b4543273537456945431761b326808,0x46cacbe34e543d2a30cfdf3473fb131274738a0b9773c554548738a0b9773c554697c2958c84e9de3c673e72295600f9e228224938f77cb9f1a6898a53c0000a595c36d63bb39e82a336cd69fdc7a47daa28ff1064d715b28ae3020182b00001d081000087c1a81c610000232173d80011908000e7c0800043a0800023304626041ca914800004c8b9e3000264400004f8a8927a),
  (0x2b2f20ef33c2d116c0269289e71128e82e1e9,0x200004520a1609008a419890b048044e0b9e30002644842c9007170100008541b058c800011282e7a16324027942c04804f200038a80a161201098285809009c8506cd50b04804460b9e30002690000134a164803898080004220c000026e113cdf7a63000276685d200e2202e9496ae26000047c200038780a161201068242160240266179635242c12011d0a1648038680800009e440bad46c30000e16028584804120800009a50b012013e227641c4ce0001190be3c303946672174803838094ccb4910b090080c10feabe25408000a5a4000e060288ffbe33198b5302a192350b78f346e823601f521d7cb5a),
  (0x219489a531fa205633808ac5e3a2210c801a9,0xa331d49ce899514a339ec000888443b43e8484e8b00023c5dad0fa12274580011a2e2380f4b524844deb8450fe57294f000029653c0000a6652cc1822c7ba119f095a556a4d78ca09317ee69193800236719380023632300046ba32700046b632700046d3f321dce53385450cc991236423b95b70b7e4469270297e161892385cf11c5ba39d454685cf11c5ba39d4642c24021b0760582581130),
  (0x3c5254aaed571a8e9932b5c9d83c7,0x16e4f884c601452800047c2d988734494a00011d0cc780be594859200ea2022ed6dbf2699e319a0795ebc9c6681e56cf32dc328400008985891dc56489163b8ac92b8d56c53295dac0d2d523198a62345cc69db9b8c8871be544c0e486df14ff263b822),
  (0x3a184f7f4db38d441319233b1e1e131e8,0x1eac851b07700466c058273d80011582b07c08984e7b000229040001148200008f41d0988874580011383c28226400002797498001128319600009d18cb00004cc28b78a9a5d160004460800009b100001310d2a6a6c65800027c69229d6d2a94a4554d0e5b4f109a11c00025464a293a453ed4b69d713492523d8a79a),
  (0xe3452a94cc19a093315cc674e72b7,0x90b2401c320142c24020306226145242e90070b805972e8d249118be24dd1fb860d99e38aea6ca79bb59c423a5ab1994e5637cd448717452800024c5570c2a492000012232263be010ca9ce3479fe94a0000926b6ddb282749ee064cfb193990b2401dfc056238cb4910000efa0282d22a32b252fbddc59d2),
  (0x6b537b323429aa2a4f262e372a4e262e8,0x2000024105cf0c000a71e24554d4000014a298c2158b8009e786000518b9e0c000aa62e36b5c4b342328d173b2cd33218d17390c9b2854450a768e0e000a574000e2d00b90ba401c5a0151a2e719992721b39e4a53c0000a595929bb76cd30d99eb643976960d774c0000498ce2b7491ea12bd44b9e180014ae70f663a5995fa5fd4c90aa8169f0a9),
  (0x42ece48cb9be1e4308f2c56baaef7,0x42113324a108150788bcb0cc2126144858120127090b130a40000494285809009e505f69ea16048048c200002698525c1c99880009d9a17480393402f6ff64ae99906d45d24f41a9252200025691e83524cb2d6bd120c1621aac92bfc4ea4749580f429a7f98a0847000094c1458d4b4400004860c2380004a20c858d4b4),
  (0x30673f177738895c5c491e2354834e248,0xa6b84711be7285812012d832c598304d96d822e319504c8d8ab4c6f07dc400004b4200004aa0a1604804aa0cc8000095878976a90b024025105310b090086e0486162a026c9e0a1600900ae506cff924c9a0a1600900ae506cff0e4c2c090092c1167f792459fd2c945b3f9a9321612010ac0a10b1121b50a40a16012014a8580480532833b5da2642c024028971844d7920ffe5ef59),
  (0x148904c3322289074589cd1512939c34d0aa9,0x15dadcb0b52e4a912d333c78eb2d93a60650159cb98d80ea0108816512080002064050b0900819010000873015323a16aa4221cf30002561b0440060111323a16aa4400004b308b9fe0004a4308e0001290c23800048f0308e00012020308a17848048f027bbd943e8bb92000024973cc000938400009384000091a04000097e050b02402468195d70f51976114ac22e7f8001250c238000494308e000122c0c2380004bd0308a17848048b03394b810ccaeb08ce798001230981207602160480489033af09e56ee4508b9fe000484308e0001210c2380004870308e00012e40c2285e120121c0ca40fe0af421124748c00097121d1ee8a6a1f2ff314a708f800052ca708b9ff80014b08ba7e0004a8ca708f80005334a7ba29a87cbfcc6748c000931935546db1978fa8a1174fc00091194e11f0000a57c798b0fd2154a0771),
  (0x13874e4e523035222c2b2e14181e272f8,0x9c0e142380004a8d000008a84000207045623a284b00009313d9a35d24a12c0002446e36c578ca111800056c2ed633e32996331dab2879566374a196c88ce0f9689139bf950a0c93e11865b1486058c06bd7983a50919d28993857d2224478b4948e525488659),
  (0x2a312b2e191b66a82129212b291e3c238,0x24786cc9e32a57650aba5d4d2b86c8ed3291bfcf0296a6643a510843a52000013e284000022a17089c9a9d100000a500000a65cf0c000a640001130d044e4d8430cb0942c14296e6610bbe8253ac14222a6657a4ce80d30e5571a400008a444423894dd345c09),
  (0x414545473f494c111512b27c7a2b33268,0x2212c921b44e9c98922bbbf01d96c056a2abf7d6d460c8ac1b898f90a5e9e8951459182cc390b89c332893233e3ef07f58ce8e2458f1599bd332c5ac9186b05101c27038a12a0001362c0000e21c008000125080004150238c1d284e80004c8ce000710a00639ac71a4a84e80004f338001c41801d29fd7a59a5fe7f93e52bb9827fe433e684c7b0924),
  (0x5c61047528a4a15c5262a88e132e7,0x176e8cb754e98803ea94e4c4ed858480412089d2d4931af014aa9992703e06a53c0000a595b4b1813460b52121dba32758ba6d26a2a0e914035c980089352c4686e451280000289d2adbb9999e50aff44879a9b61ee742c99aff4391769),
  (0x335fa9a30ed342948e1a8a6852467,0xa6046c400004a20a1604804a20ec9842c024029e13a4500d786003e03488f82b79e8bb000005128530af6954dba5c990b00900a112122aa442c0120154ce4f92d1da6f38932800025e194db3326421705696a9653c0000a6576d32844d21e1504a494f49466940001250c60cdb12),
  (0x46e93297f1622c5d4d53240a94a27,0x296236a84d280002599abde921c46d4492047ee416660001c51005065144000389e00f074cad24000013a21e925c4a953c31ded6647956ff76b2e78600052b8d4db3b62d317e6ba55e91cb01c48d69f3565c42493bc313151951b0c4c5466d75b9090),
  (0x582b332c6a30cc2c2b331243613124268,0x73c3000295ce50083a25fccf9aabe7ad25bb0ba1d738f3108b4d07249000009e50b012013cdc2e19b194f76db654ef4f4000e36802e42e90071b40174000e43c00b521d563408ac498cc0cd6d573256bf0e789521fbfec2db97f3282c5280002461a176954a5000048438000026c6c60bd4b8c896d47b264951f2e666d88daa12),
  (0xe2aa8d83c4d4709d610a332a38577,0x4e980000ad800004d8a6108b53576646db524899e642c012015b2da8d44ccc2858120127826da8d24db6a34136aa52421ee3086b9e180014ae786000532e958c2c2673c3000289748947e12e91403629002b114dc85d99c4795c94dd5fa749b8d48a4843dc60ad73c3000295cf0c000a65d2b184c4c748a01b0e8015888d3912),
  (0x4341614a494644423a4848434c6626a08,0xcb969879806908d46e1cd2570863a88891000002744b8c4507aa18062a66156627d21f880d46a4d1c0a9cc1686f6e33a21999959e3a7048c7a31af479d031d514fe9d2389d570eae33a17aa4baa9c6248be31af457a3a8c513e3fa748e163f7f238c4fa8b02feffd46e27c6db9f8d50bb17a69190b024025b04000201e01d8062e3416046c800004e8800009d850b012013b0800009a41d7aa),
  (0x428d2a326767247aa2430ee9aa2b7,0x487e1d669f2e4c684c320b1744a820b1744c9c94b0c3a7d5120000264698ac4e19221e9b3ab3000009a4819cc125d04e676999cf180013e3c051b34908927b493928c980002963260000a662e3e98f6332ae6e7ed9464c00014a356d12bc0d4cb95cb47db2),
  (0x292b2950758e4e4e585f524d1635222c8,0x2bfb07af0a64aa11131595128444c56673c60004cc260f00665273c3000299c74c60004c42cb02f75cf0c000a24000028974c60004f8d6e468a4f503000295365513ea333a6300026c72c06124951200002650678955554accf2d9b870004f26fe85a39a99b370e0009a4dc0c9b4cb9e30002758a1e8dff330839658000027c55d2a898d268d9b84576a689),
  (0x33239d7d4e533351294c662929242a448,0xa2461ff2d8fb33948342268c9800028c58000013182748a01b5b8011029353a630002745270003a2600bacec7e09e98c0009b1abc42f6b663460000a2675786d43cccf295157f0c99a70003a1600b2bcf3a492f4a9cf4566503a4500daa400866520001d0500480000133087d43a919692daa4b33ff66b766bfda0d866c7d736029280000289b2a3f9859),
  (0x3aa3352c303c3a812f922b33a1dd93248,0x7b71d7c6080308c000026942c90074dc0100001370b06560b73d972afde2b47e7908c05a3dd15524274545a5fb9523186209eb210896a49d1ac16f6633a00074ac0172174803a5600b280ed24910ed3504f65f36ba3800295f36b90b8e900a5a65a6a09eccf32e8af2525db58a9df9c7339e30002761b00001d210050b090081b805e061c9cf18001390800009c84000747c01610b090081a80400004da09b6546460000ad800004d609d22806d7e0044f3ad91d2646c9),
  (0x8c4275c22a3e2b294959555c291f2a448,0x27400004c42000026f050b01201310ccf356e10b012013e2ddd49cf180013a2e7a1632402745c2f3d4e8e7e30002b67473d0bc648056ce8e7e30002b966aecf893258a4c2eaccde0b0570aefe153334525ea766d7731f9c5330e78c0009f8511994800004c8800009e85c39bd4f2e78c0009d867589b7266f42c64804d322c3d362566d4fba8fa5350dbd3d2c4581aed9280000289b2ab20dd9),
  (0x373b565b842f532b336f99692b3324c18,0x518d6fdc6919699ae045fb8ca405319300005323d7ee32d8d4c68c000144cbe5c71defaf98522e00014b08e00012a6036fdc65686991ef106da765cf0c000a574aa18e57fa67c4fe65aa91dd854b72b9b9800009490140000136284e55202528e02000014a85804805280000991a139548098000094501000013ca9d8aaed95a858cbd5e946a5d66f090f36284c0879000009a5cf18001330b9e300027105cf42c64804cc23972a),
  (0x368dcb8f450454ce4b38110864863a78ee989,0x242c240215e01af00048016d7f412e8033590df242ee00000115b00ea5daa0b220001d1a801b810b012013cc080004006009d22806d21001cc01073577de928c980002894309c000e8cc00ac08f0f711a175ca3260000a500000a500000a08670003a31002858048050420000144834743dc4685d73708580480538faf7b16780108a4618e489e85089b018ce7830002a45133ed8fb863953a8c8f304161afef64a8b823e3a0c18a2bf71587f8afb4e88b3d971e8001d81005c85d200ec0802e8001d118016a5c8f3c55abe23464c0001410884e00075fc0190f185f05b74a114000014e28431422c8cd3979daa8318c98000294632300005488f684d9496388c351),
  (0x55583b6b3e4847525a53535558ae39948,0x22e624bd31fd6e21d4c1e26e7b4f244c00f476b60843383da4866bc110242d200dd540097aff1bf8c63104abf69a8025aca210ebf6c5828235027115df2b38cf4541629122050ac1750cc558cc36291ed15e45918bd41defc745b3377b1239863c6b0578b396d642c6804afa8c7f186e21d3ec8312af787ed12f321c9c56499510694bf8c83ad2b806e82004e91403741002748a01b4b4005601674011f8008b808000766c0142c900766c010001d1e801ba140),
  (0x2b513d1dac1d3566b1aba4c9d8b07,0x10aca09c10b48037790022016d08720287c915000008985e20882f964800004d8e0000222118a0adf0a94e98926f389cb948c5730ecdc2342db8e0dfc9f2a55b8e0dfc9f308731a715490c5b8e1236af2399be3a981eb446855105090850b4d2d91423a672ae4a4a6ea885b5072),
  (0x68e9d626ac583774893af6ad58337,0x2c62bef773374a8995aa9c98bbf974a13139d8d68466b8e962808584d8847bd917233796b99dfd08d24cf0d699292791700dec5ca14e4ba4858508b82055e2cd9de6308e3d12451a4550964b06d431e9ba53350d157a83f9d1b69d0097f88c33d0fa294f944d33d43868f9),
  (0xa4d95b3a295656e995bbf6f8df677,0x90b0048056cf42799996696629bbc162e9906be0c6165154298a4439e67403a4500dcc095b1e815c0d6c7a09973f3dc190800021304a07067e7b8322e000021104000090c10cd1c63a292c42d200dea40089f950c83ce538c3b04cd4004479a93a04521cf18cded8335b88e2294d800015b0816bcd71f87462ec7a16ebef6aba8d42169006f3a00453588361ee4),
  (0x4cb3feebcc17224ec17153450ccd7,0x50b8c838491171e237b6522162401e504000df5c00ac495225467c60a169006faa00506ed6e35b2985a401be980141bb5b8d5fa63de73a9c7b4a95ce7538f699366549226ec281032529c19f6aa290ddfe710aad35e0a0875c142ae0a25bf269216012014ce27c64f92),
  (0xaeaee33348a82fafd2edd6185d2f7,0x485a401bfd80141b642d2486aae34a8652169006fee004d4db56405239603948558e61c75509425a93a242c04804d8b0b0f0b492445b35d71d952a16012014b4ab35d71d9800004d20006fd2005c32ed9328529d00037e700340cbb64ca14c85a401bf2801417f518d9921abfa955094a42d200df84009b01e16e007237379780d1ca88c20f91be5848),
  (0x9cc1e3c7d10eb567218774d515a97,0x3d8c8476af20ee1493519ee5582cefc887a5b1c5a0d8044b4063b0f7ccca62b872b57c5e0355467c042c4803df027022c065c1580000409037080001190a9751216024027c785ab8e921116fcb3925089800052c22600014cc2467ab52667664ef9b2844c000294eec9118796991acc9dec654cb3277b19),
  (0xbe641e22231f292424212e171e1b1e218,0x4a6c0000ad80003c48080000518a16900683b00146099d7be1c050b480341c80089db5112276c704c92113d354b4113d362044e9d492d49d1d274af2f796740152d76610acd924fd43e3e5eb4d8a4148761866a961866c3144b69079e7d12),
  (0x3b5947473d65ab883f3b454d1019333f8,0x2218fb0d44efaf24000027964a2620a384e88a698e081f499484818ced19c6b4a7cd170319875ba0a4dc84224f8180009916e35a53f7bd898be06000279000013cc0001ff0510acb6c3d8adb49a8fc0c0004d200002699370f2bdb03594b38ca4103cfaf21e3319ef36aa6dfc11890ec9c8f7f9d5c5ea2844803b4ca0dcad56c8c3784902362000024706c36400002721228178a),
  (0x2b262419222a2921291e25352921298a8,0x2958e92e204ccae8a7c252548e6c33500fd4b18df3d6a899d9e6849438f89636ccdd1fea49563e2c5d33499599a58e157f04a8992e3f3a5eb2edb6f41ba9ac3664c91f494dd7f666b9075a4d7011b0b5c7498a023616a3ee8),
  (0x26342e2e21291472ae3d23251e473c1d8,0x4ed708ad6524b5927664fd3b387ff8b2fcebbba0a6347337f81d121b8a472aacd303c5c482162401f6c04000d11a002c19000009d12000004dc28589007d90100034458008b3548000026a11338b58e760664cf33b330b6947d0baa400005020cb3cd6130001a1fc00450a9207db9a),
  (0x1f252b2d27302e99f37458b2598350748,0x4f763e68b061db0124cb5785edb2cb7ee0f92f4c1fd0ace6497313b9fcbd267bf7f90fba63a03d803a4500d6d008001ada0141800cb8c81000079b010000ff202748a01ad60142c4803fc808001ad60139b9b9b7bc8242c120119c0ce037fa29a04334c42902c04391d0d3474b0ea22000024e142c09009384000091205b3571529f5652dc490418e47df5db0c845d39152be0300014e2c4753ba96fd1ad4238b191c21e555063a1aa7362f80c00052b6cba8a78df2c99fb2d1),
  (0x2b2b33222c66872e272b33212b3033198,0x4c986250e329dda4db7652a98c9c5f49de610143ce88881b2bdd249f06b8e93c5013cbd5d7a596cbe0d71d278a02690000134cc764c72d7b4bbb05692587317101875925aa08a306945e04098437b9877b5f24491cdc73c648e7545f4f0521abb05c0705f3423f50),
  (0x49222c2b2e1f486a71a4332b332b332c8,0x10001a3ec00581a53d08bc5019225370b49f1927b586703a92bb1c6e01cf354007d42b000004660b050afa21000002521000046208b2bbb249f06b8e91e280a671863ab7f0d997c1ae3a478a028900000a2600000a1176cfb40834c0e014fb44bf99df9b6a49a4cb8053f5266e677e69083692ae014f8a8ab986dc2c3b664),
  (0x180d44e30170a1808662c5a461b110b0602e9,0x12a09a37defe429a156c1997119411119cc9216ac6ab72a544d58d56e54d43821a2a8400008b17c1ae3a7c501150be0d720eb4fae022a11cb20b440000891000044c285824022617876cc4900002397c1ae3a7c501110be0d720eb4fae02221776712a32f835c83ad3eb808f142c12011e31d2280690900100034848008000232158b264a646a7e0d71d3e2808d10000468a0eb4ae01a41c0050b4803483800a1609008b8506ec1cea185cce39ad09c5c62922437f48aed9244e1195a874a6ee8ea3e2e9),
  (0x93243b254e262314267a4b2b1d5c29218,0x4f835c748f1405128858240225814185dfc120fff2819980000931c3147b531d27548985812012ca83ffd303665385dbc92a385dbc935935110a08726a400002797c1ae3a4f1404cc2890f23534800009886762c7426768e088c84d8ea72d27c1ae3a4f1404d2e088f44912341249b3080dcf24),
  (0x320fc6e3f062b032572bdfc3e5e24a8dd50c9,0x28a0007af0143a14cd72f38c4509f53a8bd8bbb18ca442dc756b8223d81c27803969e634c102021609008c204e9140379e800c200001bcf4004610c08b880000904142c09009041b94a78000144a1142821de2a537c1ae3a778a0295f06b8e91e280a500000a65f06b8e91e280a317c1ae3a478a028617c1ae41d691eb80a184729356c438aa5af835c748f140532375dc5026a10b00900a51714c75f06b8e91e280a317c1ae41d691eb80a3175dc2f267c1ae41d691eb80a1142c024028450e9140349f800800022781588a3faf835c748f140532000014ca16012014a83ad2b80693d00142c12011340a0ced9cc9),
  (0x387a49e4679327527932e2a9d63b7,0x120989daa7256c4ca9800014a3b37ce1267d64dfa3bb8a7b9310b928a4df0e4f5253cab7751665fe975a7d32255e7a5311a66364396512d4ab4c13142837e673244a233457ed258ac3da683b2022),
  (0xc3a363a798d4065171b1b362319236b8,0x2b82b80000d2c802b0a280010140b3622822800100c0eca53c0000a112283a4500defe002e034a6c0000ada54c0000a6688001f94051f05654c0000a26f5367634970000528000052db6db0132dce29be9256d9068aa80000289747cf51ab75304c8d29e916b62a24d29e000050890000697d00103ea),
  (0x52854994c994db9b4eb33aee982e7,0x1c955d9f8cd5e9ee0487254f0e63302ebf4a41ec0d44a1146a615955be686fb4c000106c08001a6d0041fa8a480010640b2d8130124c4900020b81b8e60dfb2844600015b20bb5a2e8fa5871997e733bcc2230000ad86332fc8f2394ab31e66ffa344655e6c3edf14a95cd87dbe29),
  (0x78e9eda8d273d6f68119b51294a17,0x286b93f7ab8478474a69d94790373196000034eb8008c4000100602200006a54011911340008010166b555334d00021f81d567760000854100002430602e48944c26080001208225513a63300004220800009e4000097858230dead49e4f268224f304c201054b18658131aa2600000a11b7232025765513d7b3582d5012),
  (0x5419235d555563335e3ab5363a3c33308,0x10b02402450642548f303311585a45a58bd130000411808001ab5004a2a8a4800104202cce323e4b25449000207c0738c8f92ca4210b00480553197407693348ee24a5abf5b9a11180005528b89296adc4e50ec49b246b83118200040d030400081501821692010340b9b1252d5f19cc42abaea9f62a54cd72993730b5ccfb70d882bcf108cfbf42bdbbd79adb48a0956f2),
  (0x62371718811714658023191e4f401e198,0x1520000289a200042480b3e42d20000297d5b0d96ed556a4c7b0b090087204e91403509800ac5763009a0d3154698b422600014ce000012b82f082a844c00028900000a260000255044c70d3d9c5269304003a53915526c60e9140350180083555200002899fa6326e9dcf49357ce1a),
  (0x16368bc0589dd33435373535943d518e8,0x15b0a047c067008b6141000040e80800043280a16120103a035614204042c090093e04e914034084002f800006810800457ffa250920007c38051e6912c9200001330a1602402661920007c2805f1b63aa653a600002b6000085d01210b00480568d00006bbc011bb58d07aa64d8cda1d4e7e75df9d5c11fe232b32956821e44683c663b738172ecc6e8bd80f119a6111800056c85812012340bce331db9baf99d36637404d9888d24000f7300f713b31192c000084b01a042c0000d6e80279aacabfd2),
  (0x7f05fab65e71df6d021b477062c37,0x455df257a569dc6329a9e76fab9d4c62a329e76fab9d4c6321429915642e0c267f04b48a32c00013ce000012a230a7e8c0af2519e00009a5f1ef42220a62228cf00004ed21ef42220a6223514c38ac77a224a9ecef886a77a311c61b4a7f2241ea519162c811845c899d52d22575d08946408ad754237e628e330db929093cea887fa611d20bed1471),
  (0x2c7521d46a71256648ea46b117ae7,0x580fd51ccc6ed6edeea7d9900accd2252c610990e041a8497c1ae3a478a02952621a7de33037242b324cb2a56257ff301f54cb313b7bc5e8dd660000478ac4a291000008d110dffb252523c4b4ba66724ae2278e9),
  (0x302e329797482f403f150f1398ce1d248,0x21d748074c94a94e900e99298827f30a1ae926cce9c500f6c0cd0003db02cb610f7eee1b114d99d38a01ec819a0007b206c915e9f31179313b7f939216be8dee7185e03f0999c90e7d88eabef858c5447d88eabef858c6a80e13262182644000022f04e914035418008001aa0c006c1834000014c800022d04e914035408008001aa040040000292118cb32cc79d444851249),
  (0xb19b961926233a267e152727565c56548,0x16000022613a4500dbd80340001b7b00400011982a514a700002696cce9c500ffc0cd0003ff028d00db53800013ad99d38a01fe819a0007fa069a01b6d7427d21d88cfe92a588cfe930000227045567a52ad557f25d22806aab0010003555800894fcfb6cc13142457e673245c57e67324a53c0000a1121612094cca54c0000a66446a1f60942a654c0000a2754005ef4db99530000296d3f0f2e6839),
  (0x3c3a0c7a6e70dca0442924353a2926378,0x8fa3b470bed2c22a64768e17da5846982680e9140372a008001b95004d010b09b13a71403cc80c50003cc80b362706c4e9c500f2e0314000f2e03b294f00002894000044e09d22806e3c01a0000dc7802000088e055e2a54c0000a56d0e9c500f260344000f2602cf39e368cb00004c4362a6ea445b69de9364a730933362b325382199800011d82226fea4969225f936959ae36cc54280f1865f99),
  (0x885f4c19137aae2926592921351b2c2c8,0x1b33a71403e080cd0003e080b1e3e63b5b3d22806af9001180739ffb6e63a4500ddb802e04c14265305153052c00004442748a01abc400686089b5a8000028900004789d22806aef00100000a3113b62e252de240543331c2a3f494748a01aba40044688916668981119e330852d992fc07e788f4e4cc0592d09f2393bacc89e51c9dd664),
  (0x73482921294c2556827d7a156221612f8,0x2c83a728bce9fc280a7a600644efd50400028991ebb7da4ae457840f6690c4c624cd1a2937d98e9140358880088993a9fe76c3a4ed0e9c500f30802889239b00002393a4500de58020006f2c01528a4d99d38a01f3c0668001f3c063e01b6b6674e2807cd019a0007cd01a3c036d826284d89d38a01e5700519f99cc9137e673249b13a71403ca600dae72d499486da25bd769),
  (0x291825291318252336194d4a92949f948,0x731a0c5c198dd03491be2fec9254aa1e57661d5446957a48a09d664a8a09d664c00010540870511d29b4a480010440b5c13ab894900020781a38275713781d22806f8c0100037c600b4084f45ab2c84d89d38a01f9c0628001f9c059f736465a6e44a0d89d38a01f940628001f9405eaadda220f84484000089c1a0000d10900083dde9c5397f662),
  (0x9a9a2e47514f264b312f331f598670488,0x509b00009e66200027466800100a032af46fe25426c0002699880009b19a00040180d953b2b4cc8dff13b8cd300002330586a3074928a00023105eeeb330b651400045e0d1aeb330b667ca84e824900001158271c4447654aeb946fc7a987f383bf81a52998534b879e630b05ac400004842c00001290aa852844c00028940000132200010ac0887bba850c000296880010a40b6d270449a0800109c09828ab92),
  (0x109c474b202f2b4d1695b01e4c291c7a8,0x1186d2000012b09d22806b7900100035bc800f0c1a0bd22806b770011522763a4500d6ea0022a2bec2d32784c9132142a3598dc789dc8d3040008170172258ff99150df6c000024c4e914035b48008001ada4005e29550000051200004889d22806b6700100035b3800899a9a274d3e4c748a01ad8c0043519d3ebbf278f66b006aa284580004c891c0000403808b025624),
  (0xa8212fa3697c6766532f68953049450e8,0xa4000052b6874e2807b080688001ec2014450fe089bbc273093e2fd82fcda99ae3a71403dd20080007ba401000024e10b3d2c25b43a71403dce00ce2056c706e99ae3a71403dca0080007b940105a9689b23a71403dc600a3b73f88cc936474e2807b8401c76e7f11994e980000ad8ee7dda45a9a1b11a1887d335c74e2807a68050b75d8b4ea5b43a71403d2c0344000f4b00b3cd9d358f2b98add450aacf282b011203a2fa6c888c748a01a1f801080e266c),
  (0xf8a45229158a46aaa66b3d2a95979795b0a9,0x4456901a922ad85e04adc8f2aef65f2478ff1333f3899704ca98e265c13340c015c12e240ab806b8e9c500f7300b5c74e2807c04017d3825c4821200000215405ae3a71403dc402d71d38a01eff006dfeb89b2135c74e2807b780640e9140346900200068d200560425feb89b226c8e9c500f6d00c90003db402c86cf0db174910d91d38a01ed601920007b58061b3c36c5d29d3000015b35c74e2807b480400009184e91403463002800068c6004000091412c47f5fcd9f329e0000512f64a98fddf188eb8e9c500f798020001ef3004000090410b9f3ce3ea646b8e9c500f6300800012a2748a01a2e80120000d17400800012f0931520c6bdf2),
  (0xe9454923cd61a2468573a56b8c9e7,0x858048052a1604804b282efd0085990b024024941744ee8d909ccf3231a67018b865a152000013a2968554a000048430352e764986af7a96a46d79305b512127e9ccec82ca6000025991e0574917214c2f64cd7fc579d74d0094a21dd2034),
  (0x704291065a438ea2617060482e1489866399,0x99b2d0dbe2d71d22e280aa646b9075a75c03c902858900792070000090c13a4500d7ee0020006bf7001e163417e2d720eb48bae02b50b0048056a1600900aa50b0240241050b00480568a0d498df140a1604804bc285a401afcc0050b00480558c0d489d9ae3a71403c3020001e18141d695c035f8800a169006bf100142c0120152283518b75c74e280782040003c1031b57fe93091349f2c9ddc80912fd30a86fb60b4b181328091343dac8b8f1095aa61214a5a9939c36aaa27473200001222b14aa),
  (0x2e8281a084962e8a2c2e22989a9833988,0x58beff9939a6303a4500d364008001a6c801d04428689b23a71403f740324000fdd00b390a1a400004a42748a01a40200120000d20100080850d4d91d38a01fb201920007ec805a410604c83ad2b806c1100142d200d8220025b11cfd33e88e3a758bccd91d38a01fa601920007e9805cc49e56650dc8105935230dade58a1cc046bb09136474e2807d6401920007d64015e6e47d57f4935c83ad3ae01ea8142c4803d50300dc8faafe94d91d38a01f5500648001f55005a488207c61cd017ce0fee3f990b024024904e914034bd002900001a5e80138),
  (0xfc868f264b26302e46198d2d2ac82e2b8,0x200002421000024304e914034fb0028581201218200069f6004000097c12a35246c8e9c500fff00c90003ffc02c7808baa56cce9c500ffd00cd0003ff402c8b675a9323c4986c94a7800014af254a81d9be41933cca1fbfe23a5aa76711261a2398c10b02402461498a219efe9236474e2807f680648001fda019e6af5592a52922c52ecd963e510a6544cd99d38a01f750050b0048056cd0003eea00d2dd3ddeed537173128301cd79e77ce2d2),
  (0xbf2588a431e3d8910cb244086954929906859,0x21250000a57ca306b8e97e280a500000a58c9f06b8e97e280a56b8e9c500f5a020001eb4040000284680f81861e7d6119ae3a71403d58080007ab010a70078dd2f698a958e818efc69feca31591589bbf221e9c60a70078b441a18a307c9ae3a4fc5015af88a0002b6327c1ae3a4fc5015b32c740c77de323d511e5629a4f4cae15271a12a0001322f9460d71d3f8a0264486b8e9c500f3e020001e7c05e25b2daa8c2844a12a00013cbe51835c74fe2809e400004f3193e0d71d3f8a02796b8e9c500f3a020001e74042fa4b76dad306284e80004d2f94e0d71d3f8a02696cce9c500f360334000f360352c76fec47e80a151aab83f6ef717bdae335c74e280797010000f2e022f29623e319cc48000114b6074e280795014e67a49d30de5a8b6674e280793019a000793011c6db8c2040c98fc719ae3a71403c880b5c83ad3ae01e4406e118140748a01a7e80100034fd002080858),
  (0x46895b0869c9ed1a8e502683c21e1b2442f89,0x136674e2807904019a00079040163c8ff3898959a454ccd71d38a01e3d0040003c7a00e1d22806a6e004000d4dc00f0482a4d99d38a01e3b00668001e3b00590ff8f5ae3a71403f8e0080007f1c0100001362748a01a4be001a4e11f0000a4e04000d25f00085c89ac99ae3a71403f8a0080007f140105b1e936674e2807f0c019a0007f0c015f69b17929b33a71403f8200cd0003f8200bca7c88b675c83ad3ae01ef4050b1200f7a02f1971bf60dee642c04804d89d22806a52005800035290024c1499dfe96a7b912d13183e4d71d27e280ad7c4500015b193e0d71d27e280ad9ae41d69d700f6a028589007b50100001349d22806c630010003631800ac4aa26e9675c83ad3ae01ecc050b1200f6602748a01b1840045fc121a2d3180164b4a1250000a25f28c1ae3a5f8a028946b8e9c500f5e020001ebc0587872e9592),
  (0x321b8de724239088ff5b539bf5342a294a7c9,0x8d9a75c408e53cbea6f80b4849d1d82bd257b270bcd6ebe802b0a8ee4ad1adb3f6eeb27c7b1622d0a2bbac30fcefa69d3e98eaa5fc3432169006c9300154c009260009fc000e0120eb4ae01b244004e91403551002748a01b244004e9140349f4002b016100550078c008b8135c74e2807df016b8e9c500f29802d720eb4eb807df016b8e9c500ff0802fd823400000fba020001e510050b1200fba020001fdf00570a3000089605f1c00044b02d71d38a01f6c05ae3a71403c9e00b5c83ad3ae01f6c05ae3a71403fba00ae26b8e9c500f268020001e4d0048103a4500d51c008001aa3801f04164d71d38a01e4b0040003c9600800009e400004f89d22806a8a0050b012013e20006a8a00400004f4256aa9b33a71403c9200cd0003c9200d22738eed0e9c500f2380344000f2380339a261d1335c74e2807914010000f2280242160240264493149ae3a71403fa20080007f440107fdda),
  (0x60b90ab56cca9a34b25b76acd8337,0x272e6d9e6e74a89cdb3cdce9a80cc92447dfc76bf649f38d1f7aa4358cd00aba2e69d5413a3aa852d49d170a58785a49000009d12159aeb8eca6c634b7bc14b4d25566272660e60eacc4df447cca394a57f8291ed8245e45739),
  (0x4cad71a42be4b360b8aa09335e2e7,0xa63b1be8ca176b5f58948c6674e706733b26f442f3a3892c6da7f291d940000144dbf613b03a5b72eef9b9cfccb376e0ad7e95aaf5af8fef317650b83530e8a480004a8a65cb6a9252400024c7263aac68ca4468abb5ac304a56333770a679),
  (0x6e8dec490910d6536ffcf9b3e91e7,0xaa0000081a0661140a72ea2b0000024305cba9000009c872810c4f5402000a266ea26c5939f73649b3180210928c24001138344c28111b64d2e4f7c1d32461200088c121aa007f24a96220008841844c0002996b8cfc824cd18480023e156cde9bb28880023a1564a302534cf86000236156cc23eb288800232172b251486fa67cb28b4),
  (0x58ad72c60ef03c86893b578e869d7,0x145a7258ccc92d9afebf14a6a90a65d129a127263b2c8a761a45a40e490d777121e62045402000a5956b1cb6668e326317bc99951552cc4893a29afed01ce9469025fc908ce4bcc9911ee9ec9e0a9e496ed48b10024a22a35a916200494461811e03660),
  (0x8eb8fa1a5515b3492e658e4e98447,0x800009255512eb1d522c2eb5b86fcd02999688dbfd312529e000051286ccb940652a6000052bed4ea988c533ca291273497317d102ac3cc302a38a84a00000884191828648a80000f4821e5b12e64a6080026c71bac1652c952a6080026440000289d969dd9e8ae5aee2e7dc81be11b50958eee2728465686f441fb5951),
  (0x56cce1e873972656b8e4190dd4c77,0x29d0fc614290ce617c04523984131a89db499d2c000025444469bc95402000a25bde277973343810cbfd54c31cd60c6549a3fc904a44e8da21f3f98401fa8a420004b8b6e51fa59210002546c461949498ca525471459576b350234c00004b2a58eaf3132),
  (0x2177b1516c523c594b2e272f6259345b8,0x2440b0ea10000227811800003fb0330345989a2000044d02000048208800007f20400009441152ea849000012f0b0a740d2d03280000968400002844ea62875e298000092c115fbd94ffde6959b85aa1ed44464200049c336cdd9d8b387300001250bafd63cf54857ef653fdb98b48541cc961bef71cb94a89a420004a8ce5581e553eb9a4b00011b835616352149cc92c33837207952000029616c9b479847111),
  (0x6f3e436d8c404837413e35373c431b118,0x249464000928651e0ce0d3c0a918ca3aed5c0b730ea239475daa26c8ae94649464000971936cc06698271cc5193000052c840009518cbaab8deb5d138a3385c566c5785714486e6faa078263adee32a4102556141128d6cc066d73a5cc572e50e996723aa8c8bd846358ef22b55e9211b6a224deef8b51d1723121d21361033f5ee51808078122e0),
  (0x6ad582e4ec174158c1715348a76d7,0xa92d6b346935cca19ebba92f4461dd5472a474a95aa8e548e983cae7aac922cca7f117a472bcb1d41fcc0001ef0443ecb1227c5cadbc59245e00482f34a95c00905e699d9504eab2a1585b4b74400004a426037878224900001270800009884876e85b9b2),
  (0x58bebba60e9d214d5571a44b25b57,0x2517c3aa3992c39f78f742942230000ad8582f31bd339499c139fb41ac4618633363a7c92dfb4aebc71311800020b05570ba2765dd2491baf575d95220008141849293adfda649ded87763994d61427075ffe8b843bcdf224800004e890eec74e0654cc6b887bede9),
  (0x3c654984b4cf265c5294886653297,0x3ab8f993227d5a87865e066ccece2a59a252f84aa4e1000289a692a5ad0ceb6a23932c883ff59374f100345d347451650748a01a7a60010e8a530800134bb41551c94c20004ed341551c98b4d9a46ef961c642a7e037d29),
  (0x694549212939211eaa2249212e2160198,0x50800094c1a100043702ff3b8b6844c00028940454b50a18000529ed06f2898961b48920c5d66eb66000013d0900e952434c69dd68790267490001370d040004dc2fa480009b87d3d294cfab992703edea53c0000a595b4b2593459fba9275ba0612a8a642208c154b089800052800005334460b257afa),
  (0x2e262e2626332e57447fa1cb3b8b5f798,0x1f5d8590add35b35f45d92f5d8574f3d33ed8b5412571cd60764fb8ccc388c2e61601522bba0800020240690261ef633210603a022b0f7b19910000120408000126c0d40afd73d67a92600003d480b81c0748a01a8260010c971a0a9ce529b00002b6000025d040002004050000028a126a578e8c6f0468ea21f96813d08ca6c0000ada80800144bb26c1308e4be631a0200052ec46796e53ccaca3000012a8200010e40a50b55657ee52),
  (0x2c2f7c5a3533272c35331a141f58ab268,0x246768617992cdcdab046695130000222100002445e3199bc9a83cd2800023c4598fcd4b6b023336eb9c1aa8f2a66eb9c1aa8f329eb95eb220e29a0776927c9feb03131e5489feb03131e61b6350931a8b85a4ce94674000144a10fafca612519d000052800005280000532f80c0005334afca6126b66da45b2),
  (0x52fb4623299214307e9d0488549a7,0x1b628fbed333e06000279c4aca4f9980009a661000498bf40add7ccc0004ecc2000911a6815bb069934909ce3fa48c665216664b2a245595222c5bfd53300004320a3c5b50bc9a24000217061254276d93253e53598c461fc9223ec1c1566e1a8a8),
  (0x2bae652b3280908a204b08452973888452219,0x8000093c1180000097c1794a78000144a3000008a60400004c20800042b02a0f170a94f0000294000029400002845f018000a11000045102000027e100008520400002861a05c2d8f80c000532000089e0400004f42000109c088084cba91c100000a718cecee490f0e744598000090c16314244d46934f04c450200002661000083a04000029980a4d359337dae1126e8cf2bb6cd29e00005128f80c00050890000105c088407a9530000295f418000a665a766ae4d1f90ae491649e621b317d75f92),
  (0x331b1f1981752b33313535542b3327358,0x1dc9f61fb60f9a283ba10f283ba2ca0ee9000079a80483a4500d49f000885aa492f8060002b6a10002261476cf5eb2cdeba74a8c295ab6f031869f3108581de2832a6654be84e5d4c8d56fce113be68040014adf30b647634e63bb412e8a922d5bf3849039990226a3a1440080869a8e8),
  (0x86ba9461d9699a3526ab0bab6,0x5f1f9a09243c78f71d950d8f1ee3b368b5121c5a963849fa9f6a70a84a1c27dac166647ddca92a47ddca93351512ee3e14125970d9a5b653edb6e9f3353702c806067cc384dcd0952),
  (0x298c556e30764c131e202ea77ab856358,0x148bdbb7c599f0300013a3400001250800042580963df49f330001362437b9c24094f99800099100000a65e5481763337dfc88d7353f43000134d200002967124ef04a14d272000498fa15054d94cfd49ba1ba6ad725fc259efec6d51e9840000111c0f800007b3804e914035344002191bd1112800025c6410004b42fef340a932400002797c0c0004f3280002546410004ac2fcddca8369400004a4313c66755b1af2acc806c39d511),
  (0x5d31b19768559fcf495315ee90ab7,0x8eb1f75f47a69820009a5bcfa9c44ca7562fcfafb7a9888aca400002795c8717a8ec586e4ced140a2809b871d5e9000023681000013a281f72e64a288100000a50d9ace0d99058ecce8ca944ee2ae81530ec7f7524749b6e2a50e8ac31193167d924a97b76f8b2),
  (0xc27902432a502fa67913e488521d7,0x50400028469000014add47bf65a86edaad8b088931a0f099992396d3745e0d5a6620c1182a821926a8ef6d13304001370c256e1c4955b7ef26c5a86cba80000289562c1125c681b9466503af9252340d893322470ba),
  (0x7ccdd9e9798ca3328cb2d466631c7,0xa82000142314d0f7f6c022c73164d410000a27d276d55e7dd26000045a80a10500825500800296840008b3017f91c5b14225a46a8b8b93241f7a70b04d393625857e3806141bf472a0a664c210e6a6080026b06c907f09918482a),
  (0x4848181e53b343273a192948765aa64f8,0x7c0c0004e42ac05d44fc0c0004dc24c71424c8ce5ea31c1713230f998000988787c2b2a95f018000a500000a117ccc0004f880000528d22642ecf9980009d18888ba8e5723fab3322a5810b62a14de10d697e5722e53349c8001202030f77f5000012fc09e0000040d4035802e2a5c000022a406c0a09805c55211410000a51a0100052434200045380b628ae304cc10004c902f2bba5d19),
  (0x3d426c23393e1e71704f1d291668974c8,0x274c000056c86e6bf3300013b83a1d46c6460000ad9f0300013a82d1e468d2394c099d3000015b12c2fc0300015b18439a1f605c4ce980000ada32300005738c501057e018000ad9f4300013482dcec337e06000267066aba4144d2096e35f473a10cb20674ece980000ad918000013f0c1182fc0300015af8060002a45f0300013d0d1c365d91f0300013b0cd1a3ed),
  (0x19120745a160d4666b2410cda614f37a34b39,0x4421bfa87fec9000009e567ea9741a534caad1d0bbbfcd020004eaecb69f022d542318396b95b49365890eb5d572a45890eb5d57346c00748a01ab320016fc5e240200036320097e2f120215801125a735b5204f2000001e2900661c3f31f10882da001c0117c4c264a2f44a21000023ac05f800000441402b117689e8b3a21c44f8180009fc1f80000093d01000083980548068dbb315586ea4524893e0600027d0400004fa08000127602d0000041c4020000269c045638c03a929ea350b17c0300015b0000239405810d014457418f5217b58e0d1),
  (0x2b331b27272b33151a1a30a4795283338,0x46c106c03d276a0f99d1bdf326f1b427385a38244dfcc42e648ed9b8dc0a4a5434ae5934e69c1410e382852d44d1650858785049000009a5ae0c001362d72161a4026c46ecd75c2653a000026450b01201323350e4fc9d9b10b012013ca7f51039926b830004d2d72161a40269594a576da92258245e3ccb9),
  (0x8a9524da73d5a92a8b537e9772357,0x485804805338a166ea96a9c6913a57e597334a7800014ce07f31212a54c0000a2655e1dd71b32a6000052dc0852b9fa618b6d22299502db488a669dd4118213ba84000088850b04804442a302d0911086fa59ac6292000013ca16024027979fe234575ca1600900ad953a15b47cc4233a000089141821f069f5f0e63386a408add8e4),
  (0x49dbe203c9532984b90ab68e8c937,0x243cd977669b5dc0010783310002495d7d48a129400041a0c9c858d2012a892a8edc19b84aa2e8911545d2c90fb1b251929fe0ec8bb520312a6000024918e1f9a325392c4175aa60b6a90910f969cb26927561d59038dc9aec9b64529b6118ed4544d454),
  (0x32855de6d5d5487b2f932b33458b68828,0x12205e03673504000103c0b5cc00103c0800042d031cd426b980020681214320427351000040b0200004b2d70c001230b5c858d201230b5c30004ae09debe5a4d73000409020000492000048428581201210800012a82a01afc4a03810000255ae180025c5ae42c69009716b8600094c19aa95fb935085812012a29a03d135c3000498b5c858d201262ae19dc92444b71576594a6d76300052ca6d72178d2014b4ab7157659a67c9f420a4b98c13d8048e600008641e10d9f4d135cc0010b8200004a8800012182aeef9c9200008541000024c71599eb02ca9b5dc001098331000244516a755b5669),
  (0x50514f2c27a759585d3c3e2c35373a0d8,0xb518d1239a4bcd0919632ed612439f42dc4ea162919b76cc3429b53e19a30e6e485664146e48566426b86000951a00003d42748a01ac7a00106e4856644d90c0012627aadc792fa926c86000911bb8c36e0f5cb5c06000ad8598db6830d42308cbc3ba637a26230e38f5b0a3f028c49a9c30da45038da5cea5b92337a7334b821107831dd377092631c0),
  (0x527544f61ba0a762d599b58c5a5d7,0x2a755fc2e99412b284c186700245210002444f5b8dfa86495b9a4c431d2800011a20000492f3984fa815be62c4dc9a545a0c42319a3580b227b7be123dd494e6b505499172a46b5054991731550b423c8e56c332255872580654965dde3c4beee5f00c00056c2cc85d4f3de11),
  (0x542b33433d40753a424647a22946214b8,0x129e000052cadda5734fd34e135066d48731941c1ebdccc36260008e874b28800011b08d7167a400008c853f39ec97c0300015b35c60008b85427db7567d102296f85bba99ae180024c58d28a26c860009111ee2c749b21800259d11e8725ae0300056c0001e4813a4500d671000892a44e6c9bb5b9d56a66b8c001122375d36895e6cc924d718002295668399b2),
  (0x2b3a1b2f7e6ec360d89e753a3b8a46458,0x4b96e0b6dd2799c777a82778464394a05080e16b81209ae30004760ec0000107c09b6f590642d0381b130004720b73ac5224148800009585ae18002561000024505b1300046e0e3ac522414935c0c001462c1d497c9254e535c300049c2f8060002a9400000a1100004660e38c42189e4d3823250b5c0c0014cb5c06000aa569d599be8cc9498eb80c0015a0001f581139f8b350de43375e124c27831b0d6494322dec4500000512d7180022905e5cf5a8477f0418d299d05ba8ac2e50a324e3cf278999e3462),
  (0x62d5e3f2a6d3a156a4aa04e9954f7,0x8f6217b63c524adbbdb1f069ca1cb937f94b13045730dcde20f893a8cef2827154684891185848a44616124a784d52fb2a361354becc0fa823c7f7f42458e1472450d1c28e4921c6a829995010002963e78625cd29),
  (0x973dda99949b5774c1e3aa6ddd2c7,0x1360c0010cc8202de1926b98002097b69b542a942ad5846541a1b9860780765050400080413dc785048504000878542d3182299165060e704a0525308001349f55b6e57d47257b86dfa38f00467c26c72e23928d9c3d26ee3a08a95387a4ddc7411800020216be136396b1c909c3d26ee220882f64f6d5979c318cd09da9f48),
  (0x33303f441a492a332b2e151f52902b3a8,0x16b2f47d6cffcdeb2bd23573943c8c3fe89d101319ae600080414451509d7f1a26b980021a17730d84921b719f3993bce5edccc639867c74d1aa424e9674117cc07d423da15f444360c0010e2d98dd5e49000009e5ae0c0013cb60c0010a32fd2fa5654b274f397a5e69d0fc7692611),
  (0x891a8d19692a2ce34d0a932c37a67,0x4d8980022704fa2d44d8980022505c345a935c0c00142240818a6ba9b406000a651be89f5a4ed01800289f1054ab19efb9bad599ae600086c14438637d92a550f727e9980003f50280000894170c1f8971942c4803f30264abeea0a98c31b6091f3ffd4e666341a69210dcefcf6254ad70300052800005334cefcf626d6fe62c32),
  (0x46733b603c3e5f3c4327312c303a44a48,0x2000044c22422c2ac8800021616000011109eae8ec20fc9208b9d6223cb88a8080014a7ccccfdb720380c62bf40a5da5fd18851a2e999d707651a30001010ba5642378c6888907bc46cc17238c439130031f7f3539462f1fb7ec84e9026b9c5d2288135ce2e921a98cee97fc8f6210f3a0907119ae600081604b03609ae30004520a400001e02013a4500d729000dc030),
  (0x28997ca9cad9954e869515d557407,0x8c7a88fb1e9e892c87c78e765940000144bdfefd54ad3120004727b7fc78c314dba188f775247c66d2558b7335e508761911c915864472490b00900a671e1304f4ca1600900ad8d508fd29522c2762c6e5cc85824022942df8667ff48d0db57fdcf9800021e150721f50),
  (0x4799463c1925315c1e3e171e231921298,0x8c2240008bc10811b100001210c4800116828581201210800012f0ec910b00900a3160de2a8080014a7f39e367143f54b562cac9a5589603b0ecc0000492000103c09cc4dfd0a4e89934480011d0f1a4d45864d48fa01ae95ee457a4c6a20d20f3e842488f0c4d0d9),
  (0x769a92928932cc6c8554f56ba9de7,0x400010f409cadb4875e8e344a9c00043902dd24d2c199b763b06994c4fd44436e8eba400002796b830004f36234964b5c06000ad84951e376675a6ed68fb1a9adeb34124831d95c765402000a53d9a4088bfa61cde2acf690aba3b38edf342021612010840ed8b6828810b0480441020801b16d0),
  (0x2e494b568757575759303512629f25248,0x28573a5081a99ae600086c144331f44d730004320cbaeba2490b00900a1121db8fc38ca46c1800215050b00480553174b99d1f54c85802402b5d5a337385b98400040880bab466d669f34a78000144a1cf97bf714a54c0000a51e9cbdddc1a734c303dfddce42cad7d6a5cc118c0620000805012000009085a68548000200c0400004f2d7060009e40000971303e350ed264b09aff955899),
  (0x952629e449b8cf32952139b754ab7,0x135c0c0014224081a454da030005328df39837680c00144faca3e13e8ad0c4c886d23b54aaaf5544c0001e72014000024b05c1631504a1604804920977ddacecc5a35ea6ea464f93a20c7cf331a05242c0240299cd1261825524c000149202dd254a8119d76be87fb4c73906388b2),
  (0x43504c545c57abd44aa06918c45747478,0x1395dbfbb45d2e8e228cae2c009fcd2dc20b1205716004fe696e10589354a5b3b202b5044c434642c4803d7402ba01ae013026b980021981cc0a6011b04d730004310200010c40800042880a1612010a203b09ae180025506a00000fd100a16048048902748a01aff200124018b86c8600094c13811f2000013a2d90c001288285809009d1000013282fb5c06000ad90b00480548903a0b2a8e1b0b012013ca16120108a0300007a68050000097c158b51da1334800042180a0c86de8f6674000210404e6a26ecd90c001228321e914),
  (0x4ca52a65c54aa77f367265c855a97,0x9e355aeeca763b5b6eb33f8ebc6249e35564aca63314975679a6c5041b142303ba71744c00001210ba71749ae06000a250421c0896d01800295b5ffca88330be2624592252f481b7d307e05d24932aab0d86548aaac3619),
  (0xc8e9b4368ede473269678c4d5d267,0x4286000144c992da80e7c9f08c758aa4f7bcaa6313891c9089a1122d95a0280e37c7519172129e5bce49ddab1fa018e0453923f44b8532c636418c12327457386461ee6a13b51f44c0849da8fa519600009918cb00004f8c64339cc940000279000013a2e4a692fb31ee32831ab5f9b195d99391dc4c61c8ee1824),
  (0x6fcc93479468403b36454220281827718,0x1422c00026c58106c860009585b3284580004c880000991000013e2d7060009f16c8600094865eaa13600013ccd7018002b5261000274692a6aed020004d8b6db523c99c00009919b5d180026466100026465b52309b1ae0c0013cb64300048432a54a610002695c8c1fa9840009da48c1fb00001262e14ea48d70c0012226135ea94000096456221c9a7e62a925f24f410599aaca8a837ad0449422600014ce000009b116e52f232),
  (0x674912da549aab68cd0a54cc173c7,0xcb57476966be672c00044f035c64a2a648409e49a2203b92bfec94c20004f3297ecfe9369530800134ccb8b279a2f2ee4fb69ba211187951338f492ac2e785b83e544c2e785b83e60b59f0911f2d67c249e292bb6caa3bb5202aba652eb8c4f1e99ae180025a1d018),
  (0x1e252428578f76d3c5a37754734763658,0x4dad33354e5b0cf09523ccda998280547ea0a900000200c0667e1233210000233816b860009586c2a01e09722cdf22106c860009485c1b5fec76a3f8c44800004f8b5c180027c5b2180024e100001350da699299d9888545ae0c0013a3088c0002b6200000928587179bacb9d287d09719ae180024616b80c0015231511ebf3ec1c094552335c30004842632109ef1b1a84b22c5f21182d0835fd418aa7475c30004a8b4c47afcfb06d001748988f5f9f60d9fd8a919b218002446e012515890b989000012c8cde35495544c3dae2),
  (0x49112265d290a6530a22156a4c997,0x8adb3c0ccc0001b2d004b883d58a9216e4d620c9db32335eee1d1b4d02000295d5fdb4dc3336306612944ea9e764d69cf38bd320001b1d004b857d5020002947a921164cd8c1404a6d89d5376caaf6ede76a61996515d3334),
  (0x1e2314181d252926241b297567c764378,0xa1a281e8f6e4f164c4e9443a74a5962d06a8bb6a0812872540e5d98f622a94494aba7a666b1a9e849036c6a7a2000024705ae180024706c173f22c92300006cdc01b069e13654334a9400002845ae06000a11000366a0080000524342e13654334d8d703000532e075c145e89f94e346313e6eb11),
  (0x61032bc862ef7881d4f385264d987,0x10e36bc97e7c92494322732306c45193000052c5c35bbab347b63192db8b9109b52626aba211647a58fca35c200036c600800041b0320d38840000db080200010640800012709cb000004f8b1136ca80000289000013a2000014226866e9a9b789300000991302ff48f09cda519840afd51c0afd9b1654),
  (0x624d2b562ad9c4810949955453297,0x4ea949e84e7666cca58a0b58a4a89a661eaee2334a2a7e11e8699b2efd0a464ff97d15df7de620000dc08025a48d29880009e478d246a62000269b5bf34093e94faee0ccc33a5246d82d4c92a56b81800296960b5324d6f0bf0b642fec8bf1e9),
  (0x4e393a5523191b6a5589262e505b4b488,0x4f8b5c06000ad899ce9bae030005589515800004d8e34ac2a0000132200001449a275ac755b6026245af4cd4503650000374200800040c80969d349ae3000476091c4c9a74d4d7180023904000029900000a5135107926309ef4d9919a5b59709a66b8c0011983847e6cc4aa35d60008c417d83800c0ccc40004f330375c4729a62000269751f94592),
  (0x7f7ff8534d304e373c2f292956517e558,0x2000046b02d7180023581000044980dc4e0d00001bcd004000211404d01a6a54800004d42000026b05ae0c00135820006f2c010000843010000132c098201a9ae03000573940a4c9a133a600002b64ff9696599c277b7a71e9800004e8a4d3fe5a3e666c655e67aa2b4cfc2d33b59dfc14c934ff96859955e67a9db4a9dacefb8a6706b830004dc3701dfa349ae06000a31603d3130948d7060009984000028471c1f527f133ae06000a65a69b6aeb029),
  (0x663c4331368fa745433c438541431a2a8,0x242d200df7802211742d0a84449a99b416f58f6624db9df3ecd916a0a33aa64fc76d48b8bcdb5b94c392000081850b48037ca0090e15db17b04781140001010a169006f8c0100000a642f8a2e02bfd031a71f6da86da68f628c4a62a3e1f2da607183ddae6cc7e3a623e7db6a1b6847daa3000043285a401bd900462aaad5bc58c449994f3ef035b3d312a65665a87a711b51a580182b402a01b70),
  (0x6a2682a1572e57291f75653373b44c2e8,0x135c300048e09c085848043a0ac5c3836d229000009d16b830004e8800009a86c54ed4d7018002b4000217050b48034090038f1680752642d200d01c0088fd3d14c8e5b6def5ed3216900680600447e9e4665db6def3cd31174ccd2000082c142d200dfe802310d5f825048285a401bfb0060f12aadd93f93e9fcc9ff3100001028285a401bf7005a34c8d2000013cb5c1800279000080c142d200dfa8021d18c24b5c06000ad9bc26120654648a855ea9),
  (0x35212f572b3435352156342e2e83800b8,0x340209def910234c309a24911aecd788654a858048052d32ecd78866dadb48ee694872fa3c3963cdbacce308d14445c771358eea231c30932490b00900a11225405898ca46eadd5a723a75ace10a38b9d6a8af36b8e642c2402018100034150023374f607c2942c24020081000341300342ba7b03e14db0),
  (0x81130a4e82393048700f06d36b52a89094259,0x8fc100001330b5c8581a402b942c012015ca1612010f40c85802402bc6854987642c24021d8135d57826685889009f1b15b7f2599d3000015b0000239050b090086e04000d12400a21600900a91715204d85809009b10aebd59321612010cc09ad2c212a227b2ab30b0120134c85a401a208010a39ba6b3d7c4de15d1490b048045608000429024216900687600661d1521609008a41000084e04000029942d200d0e40084ca3da217090089c1a7e760064f78e72b0cc85a401a198010693754f4e2e849),
  (0x281109a4c1d8dc926e22130da1c2d0a937229,0x3b8c8007aed8d009d1b19abb4afbb8a6c3d449b2abb96054b7ce05914d44391a7df6bf2e148cda71093c8170889271093c81708924dcb8d90baa1094a294f000029651e5f34df21c8cc9c6752174db2fbc38b892e22a289c3b9573064642c2402024044800000ff500bc1120236100002238142c120111c0ec520905c08b9000009b8400004ce0a16024026e1000013a82ba74c000056c8582402208142c04804d42d7018002a448000087e050b480345100220b0cd5),
  (0x192529262e152a55599b4f3a4d3a31308,0xaf13fa4861b3964999fff3ecb30c36162d926c95aaed8d317150b40c5f7a922e000009585403880edcc921000002745aac057de952a500000a65ae06000a6400004d8d12c057de953000009915a310c66e9c9b69d244ecf1c11800004d2a7fae0c66f922d3415019a86233638ae7f38a4a6e9ac057a72),
  (0x15124ba7507929243c26231926262e198,0x960b85a07151240002561306ea35200001362d7060009b19200012908000098874609d4c984000991a9ada8f24ce980000ad9d30000154cfc9528a0651e4a9787b3a4a9503b3490000971db6469234472789534472789b6867a48d11a0925695758cacae5ff0ddf3d30ec128),
  (0x42b8f1e308503f45250b3d51a32e7,0x2b1185624e77fbb5c634c8cdbf356e33084c401f5490d313b6d3bcdd268800089851e43fec9361f03529e000052ca5a58c099af7f60942e263189b7f9800020e813a4500da4f000890529a0002395e86e4392a680008a74ab6ee364e60bc29dbf9),
  (0xdec1d30616058f27b5e164334ec47,0x800004f2d7060009e6c46e59f2a54bf5092107f29757336e07b988d7b2b4d699f241d95a6b4cf95100011a9d0d941e20bd88d7091b1241b2000080301c3a4500da75000b80d51000116828f82ba7a2ec9422982a9653c0000a3146a891b258b2da94f0000296db50189),
  (0x56a50cf289223552994bd56a4ca47,0x48725464f59776b18bff4c6235504a8800089c19e7d83c7cccd45454436ba1a58000026c7446e9895133a4951f9265ddad5d1bd30c78104d9192c5dc39a600002591741f64932d055e8ec85fa21001d32e0fa8886dde4f4),
  (0x373a343c353b40464448c2424a4b2b298,0xadc20ce57ea422246cc9d4d21298d835c396cab724f8f84486c672116b8419cafd84466b36ce23100422481b2770a20085315289c9b7940364e8a32e8592f1d5c5a0144eefe665c88cee8e0e30000236816b86000928540000210404e914036acc002900c4d90c001230afce2950d90c001210bc602d6b80c0015b60db51c899164a8caa336ed6331f29),
  (0x706d202f2d4c7bcc764a2a2e4d4d1e268,0x29900009b19840009a5fdffeae0ca640002646610002768d7ffab8330a93ea4922dce9c5d34a9373a7174d335c18002661307166e9464c000144a10d9860009885b5166ea3260000a500000a500000a65ae06000a65b30c0013e34a8b37646b818002896cc30004e8d861fc92a0200052c2cab5655664187fd2c926f927ea26ca66cc30004d36d6ca2e65ae0c0013aafe60ebaa9881883526584dfd92),
  (0x3c654963689f234a90ca5e10d49c7,0x9c2e4930287da1e76ceff4cc80fd43b31bb6c990f81a80000289154ddc2681f3b104ccc59e304849d6174666040292084dfc12a1000099868080014afaffea8199800004d22ff38b564297be8e4e9b0805b4),
  (0x4d94403e6f724b2621242741683f496c8,0x368180026a16eb15b39336b8b0004cc3320001330c272000144ea665bb30c001310ea661b35c0c0014ce1805542000130c0b680c00144b74f04da35c580026c5b406000a5d59520266b830004c8a212019d529ab31a9302a562920ee47e119ae008242a9000009d41c1030aaa100009cc1a020005133b4f09da0200052ea508c93000009c858c684561a9b8600000a1100000a244e50109),
  (0x302e2130303a5185565e4a4d481e1e778,0x10eee6158c4a54adcc2b1894c02bc9c921ddc2d0e0b4ab97fc77ffde4f6e41a01f4d6119ae0c0013482903e02264d70600099c1000013382000026e81909a6d816b80c0015b11c1ce59040c1b30c00131828b4b53766180026106dcd5709da060009f851ac57024ce980000ad922295e68b1394122c367a4cd7018002b531b30c001370d2d2bad),
  (0x3064df0b71185e3a994dea545d277,0x48b16a4a2f8ea728b6ec000049780b085a401ae480103ea48000027c400004c887cb5aa0800052a6d25a3898fab7e4977d2a4e800092701d968ad8be7e65a3e069324193f4942caaf759666b830004c890e1c02d68d249b30c0013ca346b783ccb661800269b5f7b966d5332232d45b52f5cc447e2ff64),
  (0x2b2e2126296a4c812f4623222a2445298,0x25db5af7d993b5fcc17595325ee9c2495ad7bfcca7a2ee75ab3465800026e1700000845807406519e00009a871846ae54678000266100000a2400002846d565b4f17e8b7e314d19e00009f14b04174b17238d26c437f39aa2676284826c66b1386600001362b0ed12224e48ea29c69),
  (0x23262925a2d34c2e472f43292c6555298,0x4fd45c5c985aca6f4c9493f15d05318140d614a3260000a1122640002621a261000263051e10e6a3260000a6400002999900009f100000a3198400098419ee49484c00010a9008954cd6ecaddfc889ad534c20004ec3e1c6904a117fa48dab4d32000134f7eae11247954d03ccc6140dc545a400002621000013638dff45c4a89000013440c21e7e96b22a77cbe5e9),
  (0x49466f452a3129265c69778421291e258,0x2a0200051318b939613404000a58962cae0cc93200013e2d98600098c188663aa0800052a22e4b724d8870a06e2544c70a2b5a1974be286b14cb00d87d65d22806ddb800452f8a1add3000022de016b830004d8b0209491b30c0013233400045b4028eed3754ad9860009e7609a00022d6017b8eea9367a7d8921e953c41acd0708969227fc4f12),
  (0x288a48630170984c5c1d148808656afe0ab79,0x10a18000513eabcb11e69f35a5d5b14c0000279156fa88b2a4e495734de9727e29d30ae61db1c5b24ae39b774ca116b86c0015b0bb5a488aa5b2cc7a5c36e01180003fae00f1804b6fe8259008d00465b7f420000455c023e0000008c5805a8b7414c8ac0000115500b5c180026f05e0fc02a009fef68715248c4c80004e42d9860009b419a00022a6016c55a76bba572a500000a116b8180028466400026e16cc30004d60cd000115100d21569daee95cd8d703000533320001350b661800269062a8de2cbde022),
  (0x52855a949955a94c995aebd9a8d77,0xf81812d414dde25e64a479534a9ecfc0bf91bda6211774ed2000013ca160240279b0d87a2522c7ea13f66db6e678753236014292571dc1e4655b6ed65efa460649edecf980002161000365700284e2a200008484000d95400882d29f4a1130000a1120bd242c950a180005328defa932859),
  (0x2943202925247021732e504c60a154358,0x60ac9341d3088c0002b6c150df676ae4f2542467299b352da58c09b25096d1980002029004e91403706c0022914b448514942230000ada640004928d25494c5947bb5fc4dba642c09009141282b40fa284580004cc2605a07d2484d80004c42c37e415c50ca95ae06000a584d80004f880000508d1d90571433426c0002747f47066e6a523e618857f7b9),
  (0x782e2b2e3470303a0a1655904a7b20268,0x1500800289a10001210c34c81ed6653b07d4f85d3cc5e969e24d2353e2b02e7e648b7a5a678b4a1130000a500000a517335957f0e64cf01c3cafc8729683d6b9ff11ae2b047c800004e4285809009c85f407e00a1600900ad18e9140370c400340682c885802402a9a6a891b3a600002b67442f012015a3f6d1d526d6cef726d2c5854d9),
  (0x58792a94cb906198ed4a99aa4cab7,0x9d92acc6b99a2e29bd242ffa27249efabf6f5985ad6b12c87a49fa36be9841b8e94800004f8b5c180027c745a0d6b80c0015b106da8204cd8c905253e3c19576af49c349bb5202b5a6111800056c24a783632aed51a1669b6cbfa58c188e1a92),
  (0x95d58a652926c4d2855ae85ce5487,0x28400014a3ef13e5b199000004c8a169006dda004445680952c33c4ea5f6639023613293c3c7aa14c446e5d9a508b00009e61a120524a0000134ac7e58ee6611600013a00002745b657fb1d31a9a4a24a12ad6ac5649b6cfa1da14d08b00009b161a8a94226000144a426c00026451e10aea1430000a56c5c92749a136000134f84fa912),
  (0x25254d2566262e49642e26341b7aba6c8,0x2256fb97b312b3449599b30c0013a82c4449dd48372725269990b4803707003012acabd9984ab2a9965f6fefdf1ce9b000004d8afc270989400001448000099179294024ca35d9e6067537bfd4fe9936318f2d81b3cc61e7149000004c4242169006dea006023016a9400004f880000533089800053285a401b79801a04602d800004e8a422600014488925692),
  (0xaf5a303a5c645f40423b4219de9bb6528,0x4d7018002b5b406000a268400048880c74e6592a4539da0300052e9ded921a7b04658d3d232f7c9369c75b1b523119ae06000a671634f4025cf29b406000a25b69c75b0a06111da0300052d845f57d3cb0863244cfc3517548c454a1e102a5720f518c37b7de6ca526625f47889d061dc3d463e01b1040000048e80b5c180026081040000082f4015403a4500dcaf0008650898000518b13800013f0b66180027f05115ca844c0002844000028467000027a16cc30004fa0d1565b61430000a664445c85c49),
  (0x4fbc45441e1e224921296d7a75752e798,0x14a78000144a11434cc2a53c0000a500000a500000a65ae06000a64000028c68661646b818002892d33b5404000a566a468113292d3ad3a919f9324e2d15d4a7800014b2b6bb85268a65f52439239a7859a1130000a316000021fc049fffd4a6c0000ad921430000a116fa3c199335c06000ad850c000299f261f07d994d800015b4286000144f882f664c8f5e3f7401530000122602d7030005338c02db2012),
  (0x2e2b33ac7d4752107145901e421e271e8,0x4b8b59934f7344cd0b65f487af98188699cd08980005089085812012440bc085a401bb4801080550a18000533442c890091e0521132bf61430000a262d0fac4d10b22402458189dd1a13184d29b00002b6422800000a14169ce5b1ae03000572698feca6c0000ad91ae0300055200001408269876cb0eba93420000a1195e970efb1aa09344cd74af345852509),
  (0x7b9d9c4d4f617eb54d88224a212916278,0xb1ae06000a285421130000a685160d544b5c0c0014308000050c3089800052c32d3ccda5845ae42cda4028218450b30900a086598f8899ae06000a71e322d57d4da03000528b759a1f89a542c240209201689067870ccd703000512885a401bc180108ea232508b5c859b48052c228598480528001bc08010ef2fb8998000ddfc008536d6ad96b81800296116b90b36900a5517ed3eaecc93cae57529e000052c9ed740a4d94c8ea491a473430b3648255132252fdd),
  (0x584c302977fb7d6d81db6356c2e959298,0x42c24020e60113b44c74b4c0001071009086f0f194ed363f65954f9e568833a66b81800289490a810b00900a48633422d71b00052c22600014b089800051c308980005260c22859848051c305ce5921130000a2861142cc24028a175855528000050c2858048050c294f3b6221130000a0861142cc24028218b567508a16612014e28580480538c8584804184028000014a82b166880269450b00900a4c1418ed59b4cc2c024029105c63b5656334228598480508a1601201422858480416c028f02c23b6509422600014c80000532000105900a16012014a858048051a0a0bbcc2536642c024028b06454eb06564271329bce9),
  (0x7773709a7f5544216d572e212ea5e56e8,0x2844c00028c5842c02402961b0351542230000ada1430000a114445068d850c00029990b0048056c58e4509844600015b2160120145080004234025544da26169006f8e004000028f81888590d84cc88580480528d1e0514dea8080014aef42d132645ed552520000051880000532b10cbc15198580480508a0d5611cf653134f97ae914c0bcc4e4a5e465940ae99000020f20100037b50024216012014340c90e98d52ca7800014a0001077008001bd980100000a650b00900a1606843a636000083a804000dec400a7917e12),
  (0x2e4aa14649464a5627513324257726298,0x70b378f37ba6844c000289461b138a844c000294000029400002845ae06000a11a44e2d8d7030005331122f55010002896c5c9c4c9a0200052c4b01d0366844c0002946888631a88850c00028c5b1725a0268960d8e4cc2c012015b3c118f2f4a50b3821d0fcbcf9603720cc86140aa4a8040014b42000246e016f7d747d6ccb00c81464a97c4cbca9),
  (0x2b8c05c8e71194f8d435b8af4fb64bd09cb49,0x52b5c0c0014b40c35fc259a0b849fd10d2157191c0bfe6012001918003a4500dda1000a1c537959008000d00e00285a401a01c004000d642002748a01bb3e00168a6f2b20267c00000358f8009229bcac81638000007b3a0075200446b6305da4100004314028584804314020001ecd8010000869c01435b182ed216700c2010a008695cca58d942220000259404000092f8050b02402594040000941805b1834c36d79cc4a53c0000a71e00000940805ae06000a34168000021a10050b00900a13015403a4500dd9300093001188221b10d92a8a111800056d2a60000528a3680c00145834200024fe01449cca0579165d02b8ca9800014633680c001448285802402b65ef22500e53b944646111800056d2a60000508b680c00143834200025740657ac3085725e29964657ffb1cc32082c5e8b1929805ae0300056c0000142c0977b7219826da03218d1),
  (0x5c855b05c28c1d9891323367d0af7,0x281ce749bc69adfeff9250b868e1932a1aed2a240a9b9ccfb81fae638a128d4b2454dd4d7018002b602d00e8488fd3bceccd90d55725490d557268d3f6843ad3f68ae306b1248d186bf84b2),
  (0xbeddf9c36c683ffb8efb4bd7dbc17,0xd70300052b54b917037e28233aedde1311a8895608e7070411418c16c7a0496c7a09e03cb85ce48400008b41f0943521e64442842bfdc68f6a4800004f3196000099861b5afd9a8ab94d30000098856cc138f121a119c00009d868ca6f219fa906365ec716d4e1c94658000269b5dde2f89b8114c80004eaac654110b052631ad707c8c29508924409241edd05e62),
  (0x4ec583a2a853a7697183a4cb16397,0x4698c5f2c892db827cb8d24358c7bea97926bf8f8e21fca231e0a0b89098e843b16cb848ac125e6cc92347098b9bea54ad70300052d0384c5cdf530d6fd33142e4ccfe4492a34108c32c7ff1213642ec3e99148703874d49238eb7cde26d72),
  (0x1e449c4c311d262438446b1929131e1b8,0x41043f51000012f091c341fa9000012d0800009e5ae0c0013c800009d10f9eb535c1800269719d7e7133ad2f08ee2d9b02665a4a2e6acb24a133be2b335c180026c581923661800264636cd54b193000052b661800279b566f6b18674c12aedae5982b2934bff8d50bff8d),
  (0xad7aa41f4c183f4eb1a676ac1d1a7,0x142380004843094edac2644442380004b8cecaff09e5c9000009e5d77808e90e8452ac11d0541c42d319d300004ed100004eea9a623f21d0466f11cccc0a927bbe397d7dc9623309f86b28f18d29daea0c89514ed75064b2777ef30ec52a9193e1f000144cc64a8f700732d6bd1af1e511a6b190b77e7255b302ae85bb046443f50),
  (0x83228294cccd4256c53f0c7f182f7,0xa420004a8aeebb1a40000498e21446eb8948880000513287c3d5ac9aa25b6f7a638e9ff33286b0bab481273255174400004b30176e70491e5058b08ca566247dd923351a1187ea2847000093184700009586177b3d24000024440000948643637c952c2380004b308e0001270c8d171f0ccadc23301a6951dc23301a69),
  (0x53266d3532e924cbaeaa156a759a7,0x1bb5a44d7a66c8600096868db64e9422600014ce188e4f92850c0002899d9f6101ab3a8b6493469800009285071d960a65ae1800246154c1c01d14c44069ada4000027984580004f21d18de4b5c06000ad800004d8d784c25cceb860009316a922a87bca6166b484929d0487e0ca994121f833396000221819400042d03b4d2d2e12ca8),
  (0x30353a2f3b3f233f609580f4949859768,0x2c70742183e9255bd0742e23e4dd7168c0311d88cf0a26f0ace496486f7d798e44436bd38e9f68644c614bf712046c02ecbd1d0cd20af00000206406f24df320390800011b40b5c300049a0b401809c937cc80e45c36430004960d8240dd068117224022400002745ae0c0013a2d90c001248200002721000013383a01e51f0f4253142230000ad9ae03000573870e4cec46474aa8eb830004c8c000048a0a20bcd30ae13e8dc3b8c860c62369aa3ee9b986a466b8600090414279a615042b72b371),
  (0x28e1e3d90994ab5c9932b5c550277,0x2b098200008485b219428400041c29b0ca20000828689bfd69420002061c9052022528d06436c8b2649cdda65dbb36489943dd9522f953226191492530d505c651b6dcf467a46058b7cd979a77504891e668529dbab2c8),
  (0x6260ea552994993e967a65c855a97,0x80003cd03c1c4db4aa596305ea44b6a3d92e32547ccd99ce237f4491229b28ab33e2528989c33e92086cc992a0100052b7495aa5cc530c35cc7190cd2feeefd533c72df248e6ed19cd6542bb467359),
  (0x6cadd2756cdfa7c6ad72c56c1ab07,0x2969589d10e1a9ae2fd737ba4dd7143bb556d08c9fa1af864867e76e3aa439274d3c1abe600008541738f634444b904c24800004f200010882edc5fae653a5ccca8ca5d5a315596b98f5d7c38564af3686c40a53c666dfc3472ecc7e70a66711a04001018370),
  (0x5f69852424241d4b2137353b233a462a8,0x2000047e0a800007a3806c0e5304001330b13800047a0b7db2a982000988400002846700008ec17ab3db21b928112a57bdc7322553462b3278213aa0100052b6254f2503327eb68929585ce13f1e5b3000040d029654800004d311087753b4108776a00003f3024fd4a6200026c71ba0a66a8985c8f509),
  (0x5b6288373f30373f3040404c2b18435e8,0x135c180026c58846793d069246cc30004c8c7634adb21ff2a58c98000295b30c0013cd331a56d90ff9b5c0406612ec443d2493aa36a064c645c3324c239232752c4fbe0110e2f53cf4cb7383182e6509501c89b342ee428f4b4c4a4d4cf00470fe2a26d81a1e9015ccc543918a804f005814e00c106040800212817ec278000011040c080021181d8),
  (0x7a4e2ea42a4a18335175566cde4c7,0x4f8e00023a1d2ca232ca49380002445f9f68ea95f018000a59c00012cd33ed1db42703890dcab2e6a66b20a21d9052b17db5f06b83c0015b20b6a3312f576ad6b974fc0300015b2384951234660b1981fcd21cbd6330389ceb9a10001fa13d7550a10001f6130b1d8b648),
  (0x3f2c3c668e616d634a9a5e6a431946248,0x2990243e6b5b9398c620fe2e4a451b5b2602fa0a22480001e981798122919b8028c54af80c0005280007a206850245233700518c0001e781344c060748ef6a8be0003cd0272c86bbfc045cabee33e180008bc17800003ef80ac2107c700011683a0dd8800009716b860009717c70001158200004ac3b2000025216b81800299c378aa9000049c2da03000512ff33af7680c0014bec6b2e4c22806be018000ad849138092d9eda259),
  (0x181d2321291b595f67bfe4b76f8d6d418,0xa55654904503d1fc9138c9842c2f492ec3db3bc66499ee84d70c001270b81923618b226c8600092859b30449699725c364300048c3ad40e8e9b5c229f00c0005528d760007ce04000090848718cc07445923863f06b83c0015ad7018002b40003e502d7018002b96ac395205ac0f26a300007c605ae18002545ae0300055305872a401e896b9475d8001f0818bcd3b8dc31f935b8cf8060002b40003df0313872a401e1c5c147e0003dd02d4f34ee2a43655d6e30f405cc08e5bfc62),
  (0x214ca1431f5324242346444113441c148,0x9603c0384a1a0d76000797017bc4000048c2f830001230800012b0b5d8001e5404f27c06000294683b85440519ad91f418000a1196ac41293a580d40b3620ce9e332d5881a2684000787018c8477a8400078501a2423bd9aec000f0602e1544e1549f0001ff813b8603a9bd233d92ca8),
  (0x8c90c9e409982e85c73305cf93477,0x4f8000f7203168ca34b7add13132551748f8aa2ea16f7cd269275a51599d2fcb4ef86999a023ed6ee66224000888654e94a32c000132322000478c7438f8894000027989000234564a73e7333edda74d7353719607cf13cd220004723b55c694c87068d94880011b391f72c259),
  (0x4b275399456524534f246abe259b295d8,0x9aec000fb20285033754a1536d2264600003ea80bd4060d095280000508be0300014220001f4c06850183426c7c06000299502a35f00c00056c000026c4d61b109b0f0caad99f0001f2c05aee006e66500007c9012ae1581bda4c51809f6660400003e280800022d05ed654800004c8be06000264400004f880007c301000045609acaa7462a277b19180002b67c0c0004d2f8000f7e0303555b9264a1ad3e3b300007bb0100004460b8ca34),
  (0xe1617e4f612f1df5d9d35880411f371c5089,0x12a89d01770116004500355045a48100007f5016bb0003fa8080007c48040003c8600a5045a4826c00a01480695045a48400008b205ae3000459020000883010000453808c228ca59135c180026b05600000f1e80200008a5011c0166ffd9434923e0300014e3c000009a416bb0003f680b5c60008aa0641c5607a3f73dcb5c0c0014af835c3c0014a2d703000528b5c1800267040003f5808000229816b8180028e169cb43f6febb0233e0d70f000518b5c0c001462d70600099410000fd20200008a205ae06000a285a730e5ca6476117c06000284400002846000013182d7180022781278245a65a27a630a39839a11b024a31ebc122d332a073194de9fa65ebd3546c6b830004ec20001f7c04000111c0b5c0c001463038a905ec93408a899ae0c00139080007dd01000044502d7030005089bbf66825ff2f31f835c3c0014a000026e16bb0003ed80b5c6000886040000299793bf66874d67331),
  (0x31353c413e304295a8c9444c3b3f44478,0x21c9a0f10aa9142f4a32c5a4e4a3ad5e1e1cc402290a48fe5b284bf18acc36f7fc934faa35e96f633372150db3463181f784440000498b5c83ad235c0498dd9d229a48b73124939075a46b809119080012233b357c74d9c9bda8a53c0000a59b9075a46b80966620004b32cf316bfc0cb5cc6e35ad422113d321cdc4db1172f8b3af55987231b354059356a62275063b462c452a24648d00eadcdbd17105d605175547ac3191),
  (0x3f7687de497e5c1f493031262e2126298,0x2000045608416614400004bc2d720eb486b809d1a0cc29264c10004d8b6683ad21ae026c5ba01d6a9400002896b9075a41ae02899820009916cd075a435c04c8d3403ada4f000094874169089530400134b6683ad21ae0269d017c625ae41d690d7013ae5555113350ad2cd200001363884fc2f42544c61e62f9b34b40b2828d598d941ef2c92ea74a1d4698c6b561246aba727642a6d07bfe9),
  (0x86adb407d56edf8af9f2b60c201a7,0xdb96dfb3a8981a54624e497dea445306316e050890e6830cfebaed4c4b0b43dd4b4312a8d08e00012a340a0adc0b2284b00009313ce344e957bc94258000488cb56072b59c88a4a48cc1e781cd4e6330e9c32fb9edfa8cc3a46412d10b4a35294af1dd228e94a578ee927b7fa5d3efc9ad19758a09fe0cc6681570),
  (0x7d3be807154a44fe79538d0343c21938722b9,0x284700009510000254400011f8200004942d720eb48d70125080001258228d4a12c00024c51ae41d6906b80a248939075a46b8091864200048c3390117509e000122329e000052ca6d720eb4e35c052ca7800014ccdc83ad235c0484331000242195b675a934a78000144cc40009716d785c51284b00009264e41d691ae02546420004a8c9533bcccd2580008d419cb00011a8309600012b5abeea0000466090d720eb48d701223e0209452720eb48d7012cc8400096593415d29cb000117832720eb48d70124c840009264467ac935b1997463cdcdc26551000012a283b45690000126385f98a44a41000488ca709f6531988c114b7af1014c796677ceb2),
  (0x2f779d4f3a27302e2c3139352e303a728,0x26040d88f512493800013233080013e30b6625c232a5844c000296700002799840009d1a55989708cd30800136378adeb06526fb92483cc268468ee4ab0b2509cdb4f87295239b69f0e530c37c3caec9102e80c37652906e719e2bed1cb879d227f1f4464e33e4d3c3985565fbb45f26a9bb268cdd8c468470000971e000011040b8340d18),
  (0x72ed4aa6262e219f141966802e26401e8,0x92410004bc3210002421a1d607c6a966e41d691ae025c5b341d691ae025a194dae41d69c6b80a316eb67b41324820009586c49b3894a6d720eb4e35c052b6683ad235c04a4364a955d335c842a25928dff13da2d357a3a8129b9075a46b80956cd075a46b809085b649a59e33163512d26749b241d691ae024c71b20184a4a6c9075a46b8091100000a2649410116462ec6774fe9a5b804c6ca318168bb196f33a6080ab28),
  (0x3f3b3c4145482c3537413e0d111928b58,0x521ee8b8dd9b3031981cf03b36a6f9142d582787e9988947408c2cacc0706290b30dbe7e6bb0b28adbfd310d7ceced538d264425cea44d9d27cc9d239296af0b147c41148519848e330cc8c4e1cc1853736de519e04ab820a02e1280c01803135c83ad235c04820b5c83ad235c048c20000481026854),
  (0x27302fb2101c2c7863302e252b29472b8,0xb3e24a5cc943f080afb6a5477080afb6a671c00046ca380008d8a000235f1c00046ba20cc0fca48770a42cc28981095e0334a32c000132319600009f18e86c9c12800004f20000274564a6e92332adda584b3d3719582f3e7cd970f13c926dc356a0995330d5a8266847000096661e21924d986ad3b32),
  (0x222c31353c3a1a1d3934a4e83a37352f8,0x52e16b1210e52f9ce19142c3c1f9e4a4a3b779ae16839485726fbbdcdc08a923f96a195ae632b73505609cd420000464369ccd170a0dd803c849000009d16b9075a435c04e8800009985b0d20176542450000ad9d3000015233720eb486b809b19840009b1ca3db6e62115364230348361dfcc2ef1b4de50711a7f02ce4b435cc60ff4fecb39),
  (0x381e1b1d4b4b9d4f2927533935352b298,0x27c300011cd98523d890faa5890fb5847350a300008c85562fbdc91000022e121122fbdc920000454200002796b9075a435c04f32f97fed651800044c34b27143dfa4f2343503333515c675928c000234487b390ecbe9494781288234ce5d68049cffd422eb3eeb9057a1192ef977d76546be5df5d9),
  (0x8b19fcc4ed5bba78fbc3ec6e91bb7,0x246a71acde20d810c54a6eb4bc69e8a6ca8cc6514f7f18c04a249815cb592b594899918abff8b1912af5f49a31ce485ac181f0e604538fb3c4ddc2e08cf8600022e17038543e380008a85fb100001262f830001262f8e0002261d949000091149ebc54d000096653c0000a593d4d4da48000493a2a6e8fada77a4cf8e00022474c28),
  (0x53051cb9bbd32b5c9972df8ddd2c7,0x11f2a44ec59800021581780c12845021c1288000090c11077ac10492000012082c15eb0412a0400052d040009785fdfd720b33279f83c5946b4756f22936896ba890e60f3f06b3275918fb8fca6203cfc1c0c94c40004f33100024217dc518f06eae50b8d4a6cec0844c8f159d74272318be722f86a4),
  (0x7bf7935dc4db6d9a536e2a596,0x1d5c68899d3000015b0a277b2b09604ce9d49369d487a7e1b266524466653bd54edb3f54d3fca94318664c6a587cc6aa26d552f5fe5463a8b367d3da),
  (0x212414505757352c353a5aba4bc78c708,0x13530b89271e0a8d999b4289f03000132241bd7da249f3300013cc765cbed3ba53e66000269d9777ce633e65c925e4450e232ebd0ecc4c93e6ffdf0de3725bad406cb6e6446780000206405d01e540bd0800011682f8600022d04000205c04000116c098df5c2322e143c22f4f564e7df240000274632c00013a200002661000013d09b771146afcac62f8060002b600001310e0d1dff0f17a2d2518c8c00015b2163d075a84e24da71),
  (0x1d207d2a1b3459191e13609d1d2322238,0x916857ed3228556fc0300015b36283ad26b808c419429f6744d48b489b155595000005134aacbb141d6935c04520d1b3e9dab206d0b603b1325952421b141d6935c04420be2caa95f018000a500000a65b141d6935c047c348b2b245a5ba1eb342a1322a2891d3b5adc049),
  (0x7b63b63cbc833a9a4319817a2456757d8,0x26b9075a46b8094840001154094322d49c2d720eb486b809d9950bdd9ae41d690d70132200004942d720eb49ae022881925952000044f02616aea6b9075a435c04d200004842d720eb49ae0226813538da264e41d691ae025c6420004b8c8503608cd8000089204ab29000009a400009316b9075a4d70111c0a0c21ad4c20004eaf5620d898aa85a52720eb48d70124c84000925f1fd99c4a4e41d691ae0256420004ad23fb33899a08d00688000092c1904379f66f19200002490400004dc341e513f364a52636283ad26b808dc17ad59846e80b9),
  (0xbfa160844651e8904a132cd3a859931046739,0x129b5c83ad38d7014ad720eb4835c052b5c83ad20d7014a200004b20b5c83ad20d7014cb5c83ad26b808ea05a75361a266b9075a46b8095c10000473024f0ab425ae41d6906b80a11000025505ae41d6906b80a56b9075a4d7011c40b0a138bd7330000237812eeeb62535c83ad20d70144800012882d720eb49ae0236819184df760cc9e0b5c83ad26b808d604d2e8147b5320000234812eeeb325404000a55f84df75acc697d57465f260002564e41d691ae0247064200048e0cec30dcba66281ae41d691ae02450400021e404000117a027111c35c83ad235c04860b8000022f8172c9ae41d690d7013cb5c83ad21ae026a1000024105ae41d690d7013a2d720eb49ae022e8169dc2a69800004d8b5c83ad235c04bc200002661000045b025466b57ab10904c00004ac2d720eb486b809e58e994),
  (0x3ab19469a130a4281e130a470615841e6ee59,0x9086bc28002846440004a8cec554d4a7800014b29e000053329b5f940014ccc800093196b69e2134a78000144ca6d7e50005133200024447a1b3e44a53c0000a594dafca000a59900012cd34367c898621b3e2487df5eec3b3597510c7169a4b6f0d76247d0f041d5998c0151068e24085c000003d8403298dce7e904d720eb49ae023e81f400000f5f00d90029b5261bfc84f8300012b0d87c0d720eb48d7012f820001013008000235c0506bead00fab41889f06000252100002521000025d05ae41d691ae025d04000202201000046a808d40a4a035e6e2894a78000144a10d720eb48d7012d83c000023b81713aaf5c8ba8d640e2),
  (0x4ec19a26539fb5c2d58b5742cbd97,0x106da59d5923dbf1bf587497b2e27de777cc58762891511ae0b301b258000026c6f3520ebea544ce98ccc59ae6e6598f56f02a4231d228069ae0046ef708235f2310d0d9cc5988d28e401940a9286d651a6636e51f7233134d2708d70841b71000012e2d7940012e36a94),
  (0x50566f3e38192b2958b84d522e2b29518,0x2908001210b6e203724ca119e80012e34cc406e4999af140013ce1d22806a06004182936628002693e3056cc50004ed3182c4f24d28db407601952ad01d8066e0e914034f7002e0d10ca200002545af28002544e914034f500200004942310bf4926bc2800299c0c42fd25b40a000a268e7f6a216cd1cf55743053353feb9dec8d69a6be3531d228069d2004811a168),
  (0x8e8a181e524d724545434848726e2e198,0x4e980000aa68200026468100026e16f9cedb3a600002b682000279a040009a851e73aeda739eeb987d9370748a01a8f801d00e6a4844a3200048e0ba39aa963260000a664200048a0bad3bcda519000243063890d48400090419673b7268470000978628abd4840009685b2cc7a44c44a320004ac32acaa519600009e6420004a431d0e13325000009a651900024e15929ca3ecaedda6cc23d35a2774),
  (0x806e74481921581949241538547ef4ba8,0x40000264400004f8b5e2800264745fad4a620002799840009d1a6b6a35133a600002b68100026c67e4a966933380001323a4a9780336dd8348c474d89408800078901587d84198cc76b9d20000f0a02b0f0b7b255e1701d33094a0a501d6f7cfad90b2000004630357be7d6c8b8d03a4500d4b400ac0d1d93ba786f92000013a2000027616bc50004e89d22806a5600400004d2088669ae6f2188a46bc140015b9310001363308001390d333298f75178c31),
  (0x90b244a4ca4c1fa89ae3c4c8ca267,0x1200007b50110ba3c254a1e2477db3200007b10110b05f25408000a5757890a3cccb04bffe64a314c0cf9987649498b17e353a600002b64c43b6a3413392a59a0cc02080007a1015892a2702cf9f015892a2700cc3b115a2254b115a226d28a26041ba514),
  (0x656f166462448340261929243664851e8,0x800004da0b5e140014b0b1607498da050005243404000a116fc85f4d0f76814001450d01000289f49db76814001430d01000297d1aad9080000f9602d0caaa56bc280029400002990000f920340cab200007c7010647754a2714e24c89fcea49baad0a92e1c92ee33ef40562aeb764d800010d82c00007bb0170585513000043208000050880007b9011321f44e127c9),
  (0x60d56d5816df3c869dac17e2cdb57,0x2740b6b63aee445ca890a6c4237110b2b2c48a500008a861a2161075525919711704429a1140000144a3eb67b50703931557882cbfb413d46707c7311de61988eeaf105937270328c1652d2ec896fad0d1744f247afc4a9a3a27718a94fc4a9a3a27718db081015b1000012f82f06c),
  (0xde790c258e4f1946f4b98465132b7,0x6bc140015b1d22806b8e0045448d369d9426c61569d54480000508d69f86c8c2ece3bc4c00004842e2a8ea562db49a36bbd26d9c78899b228002461d38a51d38ab5584d56b93e713363512a5ea531247a4ecdca52),
  (0x884f4b40483745436e6b8478531e1d1e8,0x28cb00004d8800009b1c506fc50dbad398a899c2af03ab33037528d286946a90d23fb65718d3006d259431ca21c6444628866690071952d3090e8988929d3006fc326a06a2a353006fc326a06a335e50004aa0ac1500000412808c4d914001298321000249042076c841b22800251064200048e0800009f876b1af05000569d22806ba2005888d0590e914035cf00240a917b2d70784d3b51f75db88789),
  (0x40412f265c29241b71934d6c4f48294d8,0x9b3140013e2ed66a9b3140013a3aacdec84475c96dc9b4b163fb663a4500d7fc008c4b01ba764607f44f3d3a57236fb30815652c8c9800028c58000013e2a3086b544c64c00014220000142200002746358836266100026c5f21e566bb3464c000144a000009913019a6251a3000052a2c3d1ca5669840009a5d5f838a4952552a10b346580002746852550b4),
  (0xc22545704e67345219219a2b2e2b2e618,0x274c000056d040004f3408001310ce980000aa670f0fab1597786cfe8ccc40004ebbc267626600002458162400003dbc0218f7d2c984000991777384812800002899840009e5e54817632d8cbd0c7dfd7349e000120c0fb0155bd949332d26f279625000012e82d7828002b9c0000f61008878552acdaab2dd0b69b9bc7c6d25e63535b77154cb04dfc76b7335e28002621100000f57008c),
  (0x1f0a0a0241308c3226130b8a23529ada548f9,0x2000013a2458be3a952db518499d3000015b3d254b3259b254bbdd98f622b364a9622b364d77ffd27588eea92acabb0316562ff8cfe9a98040000076b4016b67d0494023580e7242000045180b206580e7244000049703438000043d809400001ef6016888dffb1349000012540800009b100001350b5e280026c400021e40400004c6080007bc8042829e6b377949310001323308001330e51df923cbc21d11),
  (0x9510ea5a8866a9dde924d52f949e7,0x24100000fb50098a37aa0200052b3ced9bc9b1450dd43f49d41268440003eb402e34a45a2670b4602529b00002b610f6dd7d97087ba74cccd785000518b00001f4a01313a7529b00002b646d028002845da76c7a4892f7452cca6c0000adb4171c7f645e2a44a7d3000009a442bec8934b67a9c266e0762d4),
  (0x515529212b291a2626302e1b1f2b62bd8,0xa620002794a592a327acce980000ad9ebb5eb065a6ddae433b535c0793249971dc6f2654ac771bc99922a9a24cbb34724a63ae54cca79bb5adf76a463338cfbcb9b4283a10f4283a2283633cc924842800007dc805a70d85cc654a000014cb5e140014a0000143080007db80682c3617319),
  (0x2e472a2e303327302e1a21262e1c498c8,0xf95c04d5b74c00004842c3bbd422491db91948c87ab8481dee986b3e7365dd285c06b92a6c7307845c19923c9947289148e579523503982a89a2331b20491ab1782d921d4da6af1d31804151312100024216dbdef4800004c8b5e28002646420004b8d88aa892),
  (0x331b1a48691fac548e3ccdeb99cd7,0x15069d4a6800026c707df716a68000264400002899ee42d44d9524acecd34000134e80b371212aaa32999b22800259db5ae92631d8a0a654863b1414cc102e2c28b8000025e177abbc49000012d090ecd0f78650000053200004860a2a9d58750a4582408d48f972b04810d09f3000009a64b289f6edd2),
  (0x3c624c373a4c70d0702241662441403c8,0x132be2981510a04549e00012236456c03cb3c318c00004b238cc62d847249f14b409048222f8f827b1d70cc66bca000924148110162e142500008d605b2280024705bf2000013a2000026616bc50004e8ca00011a40b64500048a0bdeaa49880009b1984000988722f535763dcdd7499880009e5eda9164d31000134cc20004d8eb6a4213a58b37033636450004a43ea14a610002698f8c1da9840009da3c60ed),
  (0x806f4a4a192624192626296dc5686b378,0x800004c8800009f16bc50004c887d8da92620002799840009d1759d80d134c20004d8d95c84eccd27800048a0e7c9c093097a349d5cfb02494a90fdd6612ed693ab9f5cc94e5487e7b2efd13acea9a32c0001322400001250f0d0bca519600009e400004f2000048c200002745af140013a21f4cea33c000134d3100013634cfa67693c00025c633c00013b9f26a84c00004a88a25b4),
  (0x1a884544f180b88ca286a58d619148fc46269,0x66ded9db80811996b4692482d3a5ef65408000a5468111c57fa658cc83df8d4949ccb90cdf9a32c0001330982c0328c9800028948cf00004c424513080013482dd5ca8c98000294000029633c00013e2000014cb5e140014c80000518cc20004ce0d3572d19e00009d146bc28002899840009941d1563509c780004d8800009b19727e02670f8f4e514a79419a6100027a1d041743d7238d266041a22d4),
  (0x24212a285f8d3b2657424942492629268,0xcaa635566cfd5d02518954d0bccda02086eca400002761000013e2c385e5a8c8c00015b000009d10000131828ab121c4c9f02730f413b19843cf5c1664d8100000a558879ebdccc000027614ff2e6254080013a3cffc03d198000092a0565b5dd2000024981c2e72f62527848f6ac89223100ea633d9aa732),
  (0x9f2fbd4549949b8d999a43a7b7767,0x48d98a0009f1882d0112a0200052c6255762f3335e140014ce366280026c6202f0c4a6d028002898c4aaa9e2663055630ba985c14a48c9c08f625a5348540f22000004e60d08770aa6400004e2080000518c7466b666186eb10864a87963c4cc8e11de856215c9b26200026c661000267047a1156a899880009919840009941b5c92c89),
  (0x19135998562c2a4f262e4f3c5b959cdc8,0x43b00a2b00a48748a01bc180121a62956a95af0a000a53a4500de0400800005334314ab63a4500ddfc00a1860af92a50faf13d599272182384a53c0000a5959298a10cd30d4d0764a9769573af4c00038ed00320faa7b20804011d07d53d90800011fe024c03907d53d91000023f405af14001350a82601764729f7fe49089c00023ec05b314001330b6219a5c1bf4e22a500000a65af0a000a59c00023e405b314001310d210cd2e0dfa711),
  (0x7e85ce48c910a93c8521a3c852157,0xf1f395570ccc518ca0ab04a200002461a2c129000009b16bc2800299c314b35af0500056ca89f48497d78bd6cc21848a49a9b3de2ab30e53b7a5221f6248495139d66b580689b6b00d2b110d62424a8a613358050),
  (0x852f8485d13245530d4a59b2532a7,0x9af14001362c3a95246cc50004c8b74325d52b5e140014ad98a0009e69a192ecd98a0009a74174b4947dfd913a15300001290d0f3bee6900001270e000009b12f0c9e25000009910fa840d1913386291f4c0000269150125032101bc88614d8309000929880009a592a01fb9653100013b2fd8641d6987e10e2d9232922e99d2),
  (0x276b66a660608858303a222c2b331c378,0x4a0dafffe8800009185af28002461b8ccae4921d22806fc6004869c361229952b5e140014a748a01bf080100000a668586c245331d22806fbe0050f09552bca50ab00800005289d042959c7335e1400144a1d22806fb6004709540b3a5b40a000a5959d0428c97f30d6f349039e4c92e458d453988d62d4a8910cc125c08c93ba992d33491ac0275902bcc180ab8450000022081b8),
  (0x81fce9e328cf4498a55a933714957,0x908000047c2d860aa56bc28002940000299000047434860b24470ba560c3126485cf49d5678f26a0762d4800004d8e58958592d7828002b65254bbdd9376bfe6754d0b9148283257fc802194d72dbd23a4500dfb4008c64526ccc94d22c32f5358050),
  (0x494821353952b27173234f6c236025248,0x265b14a231c2db9a5c54a58a5118e16dcd2e36c0c8070a300008e411ec51800046e0941b2460e9140340e800b834ea500000a116bc28002844e9140340d80080000514341ec6bc28002993a4500d03200260953d0b5e0a000ad800021ca01138fb5aa857144d8748a01a04c00682e6a9b86000086f804000028c44e2fd7ba12321300000998400021b601084d353c48845090d73d2399),
  (0x53156ac613dd35749d635666d62c7,0x14cbb33e759800020130064032a85c23447b01221f82420e992c3e73361eb4a00000a246ae92eef27cafcb9f4830e74232d6ef2dc3897243a1e7cb5e59846b3d3598644a1d9a4225248b7a4ade0b1ca957a4ade0b1cc53f4d0a2a79f4aec88bfd6112fa4),
  (0x8b214a156a4d494d50c9d91110ab7,0x2c000080d40119f5e94c40004d28cd5eb7243f29fc44d995735d9248775c6d4b2a35d71b52cd2119d10000404e008c2ffd248c7e2b1cca840008cc1459d3d0c1ca645305161de934a620002698778633129880009da3bc319899e1457924bd7667ceb2),
  (0x42a6eaa8ab932e34ed531529973b7,0x898e65091cc5e19ad66000081440100002510439a9636bc4000940000144ac7cd8c5651ad9c3d8569ad429d42c9f6d9c3cab29b8504a20000810c01104a58fcf100f2544c924c4fed9575bd6e594d6a15e7b647975bd96974dc0000225052c28),
  (0x9f63403b1e28382319291c5f19291d448,0x2000025104a000004630200004be0800012540964c000040e600980000124c086a8100014238f8c15a8100014cf9e8ba6bcc864c7b0226786c800004a60a6c5529e5083da2b7ed23c761e13664209d2a8400014b408000a661a828ecd5a66a1a3b149bb3213663aa08000529ed6c8bc9),
  (0x4290ccdcbc52264686c4a4cb9ae47,0x26b5f1c926474f22b3221d289b1500045c342aef5da58d8a80022a1000013635bd76a00000a24e9140345e8009b396a9223d05bb334ab0e1dc952b0e1dc9ae1b639248748a01a2cc004b0db1c951000029479f39d2eb347fd86a992add1e673d5309013815551d0a60000046502080b80f4aa8e8),
  (0xaf4e8e6759e5e3fa9521e40b8c9e7,0x14c80004d31db224b49cbca6400027699b224b49cbcc00008c1012f5f35bc2929900022fc0616c310e60a6a22124598b9ca24cc6000082ac01b000034cfa0008c4d8a80023104415a714886c540011782000027c5a7154cb5e0a000ad8e9140346b8008d3e5d912cd572488eec766cd2cbf3356b892a12df7fb9a42f4dafc9d2465f93a),
  (0x7bd09e983b9c6c22492123753e401e1d8,0x150000049609d2280690700170893a520000136319600009b1000024904e91403482800800009a849d2a6bc140015b19600009916c540011640e4a4df6d800004f2d9280022b818c8c000154b6d0dbbc98aa0645f3bb32b3b17b8002298189000229818cb00004eca192d93000012f09d228068fb00139e6e923633cdd52b5e140014b48cf3768afc48254cafc48266bc50004c890748a01a3c400498293662800279873054d98a0009a5ea8c6cb935393623c934),
  (0x488549e4fa571fa7694ab66850a97,0x52a908419b40cfd09334aac6506647a6ab49f20bdcb6534c748a01a4740046ed78aa6e9b8cda00b38e6a2c225a59310001362af7fdb6532a269880009917bfc12786a5ae558855b37dcbf488b49b3300213a7bcc58fdd492263f75243cfd5360d9),
  (0x41497a2129391d1e92edaf787e75585f8,0x2c0000255813032b5366280027c7512d089d7a800226405af140013a2a744cf226cf3598247d2a71fd199b3140013cfb3543f566f7dcbda89a32c0001370b8781d228069370011c07951528cb00004d42000026a1000013d0b0748a01a4d400400004c5022f0fde25246780002661c9900009d869388000a117bbea137466640002721a4e20002997c0ab8430a634c00013e3420001370be2688b0f329a100009a868100014aff33e678e14d919e00009b16fa8501c5951319e00009919efd8ac4b69),
  (0x444d524f5d94ae4da8421e23458745758,0x4f1a85197ac893aa24d31686560cf6bf4948a847520d6be3ad27af7b18d940b51b886917e07a335ea0008b5016a00f4015709af500045980800022cc04000113b008100b89af140013282500000425200aa05600001a6fb000432461b3140013183a0d8d4ad7850005280000508b6628002610400002961a476366280027e18ba5508ab45aa572f7126420000096605a6d954a000014c800012c40b5e140014cd06d9646bc2800289303675af050005738d98a0009987512d449),
  (0x3350262a2626291c24659e292126291a8,0x62502d2ef1bcd8748a01a614004f037a50ef0cdd24a89533e72ccd188a94495a0d4e5994c490493666104c6a221bb499d2000013cb5e2800279d11a6f25088c0002b6000024c4e914034b9800992a3cb6c8bb5a50b7a6381962495a8021a990badd753aa6099a68),
  (0x35352731305d3a144b6ca478565379268,0xd664d13a4a708eb325ef95448468a577e66443b049c827292bbb7a158b1cb5e0a000ad959906d2a890226330666a625118c104c508b00009984c11e9d4a1160001310800009884878c1baa66111800056c800004ac20001e70801685b51f49a24000094840003cdf0021254819d9a50000f374008495205866484d80004c8b7c47270952b5e140014b09b00009e68f11c9c261910816b2),
  (0x26791e3c654a212919212494464933578,0x15955446acc0a6009d228069c500118bf9eb5e0a6a1d6614b000004d8d8bfda9d3000015b00000512ada8dc4ca7800014b24a966b33388e49921c8d1f958ccb248d29009d424e4a06e03342380004b8f000008a6040003cff0022877d142580004a88f50efa50960001263a21c9a4a4ca692a2472cce980000aa47aed7cb0ca9),
  (0x262e621975cc43251d4b21793b23131e8,0x109fa8279922d4c38c3b530000221406600000f4c4008c4e1e17249900009e8489c00009a8441baf154ad78500052cc80004ec2000014cce00004cc2000014e34d78b4c80004e429a2b268655bba6b3228ac1a9b100000a53cac5be1358711512817c013a4500d3a2002337fa3b3514d38000134e8ab1a46b93f0132aa5245864da),
  (0x191e202981e3b5827e2f54303f575d5b8,0x20744691e0e88d52de2204b84a8baf466d00000450809e000007a9a00601552d1000012b0c2380004ac2000089f010000246810000f52c00879dbf3592844c000299c6bc280029c783a4500d3f60021e76fcd654286000144b68140014a30f3214c58b4c28600014ada05000518fc1f57257173237cba45ef4a8400014aad734894722e66d37362757c87e173e5ea4dc198d089800053381f2d39fa52a1430000a265aa7eb07525cc28600014baec40646eaa11),
  (0xca4d367524d3265c79ba13ca0f237,0x84d80004ecc40004d8d1e02aed2094a5a137f44a00002430400004e899565caccd2aff42fc666e6a52d058b6256955d624ca35ff1c468d3712082a44000009d1082a9246638689c646133c89c598134ab291d34dc54649),
  (0x2313171825246376ca721744302452768,0x176b9c404da85497a8556ab13b2edc8e009b2c5871199b279c0012e32100025c7d0294226000144a10d94ce0009516fa05422600014a000014a000014cb5e140014cb653380024c68f40b235e1400144b65338002447c48fd055a3d9b279c00124c87abaf5f40085268d9e08aa7e8a11600013ce70e0554fd284d80004d33100013a30f9054b832),
  (0x357b573a2895a11820553f231b165e198,0x3573068c625a233a440009e654c0000a5f29c08e1ede674a20004d33808d7d80b932d99539d3be4230858140df9000009f16bc50004f8800009c8400004c60be9b86111800056cd7828002a4480000f6a4008682d2a4c6c6d77884f48a01a95400448cefbf66111800056caa376c55ac4409943d42920a855200004f3402000a55f99afb36e45a),
  (0x3e4544222a2421246ac16a4c247168518,0x50898000533896154286000144cbd06fd850c000297dccbdc9b1111516a89a597724971d56c5d9a1f8d48938eb582ecd29e000051294000009c85a105529e000052800005280000518800009b85af0a000a31a04158800001350b5e140014221948eaa0400053293d3a3e526c97a7d167a9100027c6820004aa80f9de7f934a7800014224000009d1063e754a9800014ca434e29349),
  (0x67b6a66b691844411e49702b752926298,0x4d7940012ec0f6029001e008989af280025c81000025c810000249c04700000090680532844c000299c6bc280029a1d0680e914035518008ea1430000a25b40a000a5861190b0a1800052b6814001490c5411d88904aa8400014ca4bd2fdda10000513ee6b0a4fb1b75134a780001462c45aadad7828002b400009150190d9a1f498e23b55a3b3af0500056c0001eee80111daacb5916a3698e74cb0c73ae24f4f0121b59),
  (0xcf151be8094c1d88854933c813337,0x53400013ccc40004e8a534ce2da200009a67e769064cfcec0f49b1af140013c890529880009a5d9f65e96548958b33d38a92085dbaa1000052bbced1049a4000d491e47dc8fa6607ea4ecf9eb56b908113195550c4cb6e6ee629a9f9),
  (0x527371302e212b29212f572b2e3d249a8,0x986bc50004c4220a126d29c00009916cc50004f89f3fe2c894e00004f2d98a0009d1b4aa8b0e6685bfa07b54a6e5e84e9fd39ade18c9243b8ec13c32a563b04f0cc562b4492485b1b11ad952c22600014b4ab1b11ad9af1564ef3a4f3060e8fd7cc748a01ab34004e26042c1a3200001322000027c5af140013e200002721166a),
  (0x1e1b9cce86f94c87614ab78a612b35358,0x4ad0eaf54d0eaf6847000095c1b80e91403581800ba038ac13112284700009541000025506c0e914035808008000126c095826224a53c0000a25183000001390b5532fc36ca53c0000a500000a500000a116bc280028440000282100001370d094cbf0db3000009a855d25dae2a5427800049a0cc20004cc30d601140c5ee613c00024b074e34c4739dc23000009f156fd3d6ca95088c0002a9484b000091c19ca20004e8b6d7ff8c9cbb984b000091419ca20004d8d9c84e0909184612c00024306cdda64b3a26232b7e6cd974a6fafff0cc23f2a8fc0b38a9b11),
  (0xb708f2a473744452992133c952137,0x1000009b858000013f0a5d2a400001350e25268db5dadc25cd14a416597caed5c13100001f35801888759a800002990000f9a40084ed4009800002890f105dd9912520152f4c9d035b425a55640833487521e8779aa36e4c884c955c4d4ccdd94),
  (0xc0d12244c9d4994cad4994293eaa7,0x2000013e24000009b85e2ecea9991076d44925c9505a26549503c3664f88e37128e55d765322ff7bb0329b6e7fa48d11d152521cabaf71655fef911a533d7cb4ac13fe89322da4964c00010dc802748a01acac004280304a290081d2094),
  (0x47272b2e3d97296c744a2a44292633288,0x2000013f0b5bbd394949144f8019956e92c0dd22d4f0afe39cc000049d025ffc6a111800056c00008ff8040003eab00229305848c3fe02e666844c000299c000047ec021ff0ea536000056d0a18000512ef3b135261430000a5f25ed4859b1e5de9824a00000a24c3bf7c06554d0e25ed33a65165d92bdd48541893984241ddcd4),
  (0x1309852c47caee12532e9811e762a8e46a669,0x8fa239c64a72aebcfd957fbe42594d08e000125c0ae00000400f002748a01ae04006d807945934508e00012540800012540dc000010034009d22806b7f00100002564045164d2844c00028c58f00000443e009400001f65801703b989894226000142200001423000005342000088740100000a0c10000fb240083c2bae566111800056c1247c93e94d0a18000512ef268e4fa3be61130000a54ba89d2b6578c46a140000110a803600001f608010a650a7594800001490800012bc0849208d61d3000005088cc9a547b0bb9922a4d1aa67fdc97e67a86333c4612c00025f0671f99e9d7a2b11),
  (0x48653265c650a9fe7b0d0f2912197,0x28f11ddc26dc57e90f447a1495a55d870b28d7fc1272d4d76b7d2b0d7e3249d2536f3d9800020128013a4500d72e003c401415150dc82a4000026c5af14001363a2d3ea4c40004c8d94d6d4172674c000056ce980000aa67e4a941f33a4a94d2b3a4a93c6336dc374),
  (0x2551212f3b70298128625a26294829268,0x112b90f0d9d7940012140a88168cccd1de9e649b164221c754c000049209800ba844600015b00007e160045260e49837fc05e6cc0001011c009d22806bb90011300324a230b087925200001310d00000272178bf1a9f19af050005738d6d46826b2545ca19376b02ee14c000049a0a92a2acccabb579450a64f88eee12),
  (0x208fc6e3c21a4a027b761ece024130a4e6529,0x43d02403aeb11718a9902403aeb11718c21ca51e84c444a29a0d9e816166265c2297e71f4af6a3140000101ac008e01d22806bdd001370081c400004860c238000486080004069002000048502748a01af6c004000091a80472844c0002894e2c00003f27002d0b55422600014a000014a000014a200001490b5e140014a20001f92801a05aacc3835e140014620001f9180108045a9af05000552800004ba084ec5d892f0b4fb1983c2c99a64c9209257d342260001422400007e320042009ea4850c000299944ec59c9),
  (0x24181f2926763341262e4ba54b2924198,0xa49ed513322ac295162df6a482b6a1713292a2caecc000014c8000229f0052624a821433448bc0241cba629b0045da98cbb532d4461f89465728e7ce5330212100024e18656520000132308b0000991000013e32100024a1d16f353400013cc94d6d42c261a4a94dd33a4a9271b36e1cf4),
  (0x5d5d756b6b975e5c6d0e13b922a57,0x47bfa07b57a6111800056c8f7f40dee54fce203ddd0734226000142242b7d93b1942230000ad91ba77756dea9d42f857eeee750be15f91b98e9140360c8009d0e53a93484e6189d717984060792110f70aa5844c0002940000299a3dc2c9e2b16a2af0040003f5b002b1727ea2690800127828b09eb5415b43a89),
  (0x81a9552e515a7cae302e5a2e4c2f28ae8,0x12000040d500200004a84030390d92532a5844c00029400020698010000253e01a16436494cc00010344009e8d2a85948ce9164b2a399af140013582b022909a5c366280026904c110521354a2d98a00099c18000028218b7b8613088c0002b66bc140015ce1d22806c390011951fcf2ccbd7e7c12194dcb4f8f0ab73af140013f0c877e76639d4acb437dc06f336628002761eee9462528bf5ef945a6621c5d284a111800056cd7828002a943a4500d85200232a303c19),
  (0x68801d1e3bcd522319a4be524d7d334e8,0x9af0a000a1121b314001310a3ed785000532000014cb66280027c67d1591eacdefb9a0e9336628002647dc2a111800056c000103ac00a1d22806c5d0010000256e0179ab41bb22800256c05bae499c4addc92349b84d0a5089800053380001038c00800012af00bcc066e09422600014480000513000040e100200004ab4025f58ea733310001322eb3406e44b4d3100013cbb5c10ca6ca000081b60040000953804dfd0fb87d30997a651557e66c8a00094901456d7f4),
  (0x1b3c191ea36c12232123526c2e2b2e7a8,0x12232c2a8100014aef55036d0e3746e4c2a4d089800051284500001043400800012d90094205a850c0002968100014ca3d0ade899a0aa7ec56d24c8b1eb84a98b1eb84d089800053388a584b52508980005120000144d6500b88b2c97e7c077b4d077b22d5b269b6c5e9b6a66bc50004cc260000048680b58ad224),
  (0x50986e3a3a3721431e1923191e9a9e4a8,0x850c000295f0fa4fb699980000139c0c80000413300270000012ff008e9328100014234080013940be32168100014cc54e0da040005131504768100014be9a1ed8c23b9aa89800002845eaadeab909b136846fa6eb925f9337bf9a75d4fa26844c000299c0000133c08000411b003c14233aa111800056c286000144d020004cd032f42b91261430000a5f207d1599),
  (0x398fc40730c88c442a1488452586e4b060569,0x221af0a000a51a00003c0a8008a454000014ca374cd3db4ed4b49d9bc70004c43308001310e9d7c09367dbfa5eb90b393629348cd5132ae5c5129d13599c19b413a5092c4aae0f066240cc00000255405154fd2844c00028c58000013c408c0000104f400c400000481200bc4aa7ea1130000a1100000a11800004ef02000014082000104ec008000051e080001203802341fc726443bdedd5e661430000a25fe67a0196a9),
  (0x2b2e527ceb7d2b4a4720687746247b698,0xad464a7e7d32bd04a383fcc84000903805a1c0ccbb34226000144a08583645000498402d7d089800052800005280000538b5e140014e200001490b645000497c0347ea1af0a000a51706c8a00092e805ea55450d855307681000142343db19dc9a04000533e4b1de9b30b63129305840080001216802249499d33422600014ce30d91400125100bd42a850c0002898454c0d88db89849800020ac8013a4500d996002b2e0735055c009d22806cc9001a0b81cd),
  (0x98eee5913057357d7eb3543049aeaaa88,0x4d78a0009ae05700f80920000009158050938a4d78a0009aa0400004d502000026740400004e380940000048a40290c635088c0002b66bc140015e3c3836450004a0c0321000244e0143d624d09d7828002b468506c8a000940806787a2536cd8b53cb12154ce980000ad8582f6a24039138337cbd9d08ebc140015a0000264406360bda88fee60c280100002451005e27050da34e711844600015b10d91400127500c8400090c805e1e88533300001273009d4f2c61cd34b05edc57bf330e02a705110529f11844600015b2000009af01000082f6005868c3d0f5d660000135a02d7828002b400020bc801206a791e96a9844600015b000009ab01000082ee00706a791e92e9),
  (0x3c3f4a70984c544751505f7c81639cd88,0x9f1cd99f3481110959aa947f7a5351130d84c48c69227fee240000264510a91037251aee092914f2000014a858048052d114881b928d7704948ca59e5ebd247aa6e5b122b681bedd172b9b8af68cab16fd7f4292b064491233f70b02e939cfdb152119fb8581749ce7ed8c748a01b44c0060d40010f00945800000360cc0020006aac40013808e9140368780085d0000006c188005604cd8000003943800db6002260800020cc801d68000007285001000085b2005309af28002512012d008900000085ae0040e0031800000d554800218),
  (0x4656c7214a562137212b2f1e212f292e8,0x9b150004420b85aa5294f000028946386c8aa9a94f0000294000029400002845af0a000a1100000a51a48aa9b486cf91280001190bd468ba0b675ea0008b850eca22c2ce9a436740944c2851a2e7a59a436734952d1a2e79997ce21b21def30ef151a5623cfc4a48592a44d4cdc1569326a4faed80180e9),
  (0x593646689f8a3a3037413e553758403a8,0xa240008e84770bf23c4df92566637b6214230000232173d023564440846140008b85b1efc9491524000027984580004f8c48001150b6e7f3a3062729a6000013a318500022614ad001a4825c469150465f39f311a68ecaebbce4a54123cf4d88454ac39f79da8efd31b75fccaaaba3c146890002391dd186c610fc94ae836d27e788a240008d9ca5a5ffb30bc466bd40011282503c26c5400111823b8),
  (0x222c31433535303a555f5e9e9ee86b6d8,0x8444db9226b6e4097d9221f0488ce7a54cc921815ec7504e4568ca039c38226b46501cc9e1186b1880e02721a971fbd858f84600036bb800b8c1de836412c00006d7500131519a43a421000004520b5dc7c261cfc8800009716bca000971000044e0b96384b9dd011246bc28002892230a00044a0c6364483b82ca662844c000296116bce8002961130000a662400088c182d958f7272d53551a2400088416d857510d6d81a54518500023e14737c0ee4589c7c71),
  (0x7cf21b56f8a40c2a973afaeaeb3f7,0x521360dd840475183ddf11ec37f6624d7db6e46880196a335f4a7fac8ce49ce2ec6ef5e045af0500056c1e0d0142151f98a531e20a5d498847b8c304a0142e1a2c27d1000012a2d7940012a22befe09246ba7bdec5952b5e140014b46a7bdec599dcfca28fa522000249a6f005411559cb7435a5828a00d31),
  (0x61264a1526532b52654d7e1617b07,0x4d88787ac18cc00002645201fe1584a7900000a5a07f8561307f656924d7d5e086cc9551d2457d58c9290a551ebab22fe1a10829955ed446171f91c926bc2800299c53c3671e996bc280028900000a267542c28a54ed028002965ac2914c2edcd8f84e17fed2858522985e79),
  (0x18373b6386424d4c464d33453f1b238b8,0x11e02c141000206811dc28200040b02f05c4d78a0009a85400002048153c9af1400133080000998400020381e1dcab5e0a000adb0519bdd78a0009f194ab11dc4ebc50004e89879ebb0cebc140015b0ac4669319180002b610f3a6d1982b0594fb5df336628002698e85c3ad98a0009da685c3b0836852c6042e4d46460000ad800004e880000508bc4ed0e09),
  (0x58c19993f4b5d356ad7264cd172e7,0x5298503896ccfb9f95f71693ce5e659daf79951ed45c4e26349af0a000a6714a1b3884b5e140014480000513287bb986ced02800295b6a857e85e994f0d8242652ae42fd19a45aee2d809399ab1c0b09256e9fc7329252a796dd9a999bb96b05ee5d6a5f771029),
  (0x27303741430c1012bd4d672b2e471e258,0x8211682b210eeb9ef90791090e264b3a11124a6c73afd4b090c4797552506a82be5465821dc290b8800009385af140013a340000410809d22806aedc001152a44366280026c5d9dba6a00000a65b314001323ae3bf84d1d2aa957194cc15587a8a693c00025473d3f6094d5be2e921807a892),
  (0x26302e6026834f2b3342464852532b3a8,0x8d3de826ca7ea9a76beba7613d2d50239800011a20006e410013455e8996be1f0924000082e04e9140357ba0008c305abd95008002965e0528d8fe98f0478ccca4d961435be48e66bd40011e3c035509b15000468b6cb59a26c5400116371b010926bc28002894186c51bb2da0500052cb4d183e97d30e12d82e149665c8b5bf66111),
  (0x5c7e374c373a353c5c3e1369a7a67a348,0x908000081604d588c877f72a2000052d02000299667e729ac90f84690bcef2c6491143b02230100e720db98c617772a915a229ca0037e3eb644645c9a5c8cdbc9375a7cfb19ba445000043609923d9cc1148e62330cf995bd9aba8de07084000011d08001b944005a6414400004b8b5e50004b88000236100037278009d08f49af0a000a670000213813a4500d5f680021e11ca4a536000056cda050005131ed980bd59596369427f839),
  (0x52f5f61c0ad4dc70655514cb8d2d7,0x17fc36ea74c00008cc1b08d0a200002521e1e9a1488000084a0400004e88c00ad400004942000026c46762bc4cdaf0b0e119b248c4d854c00004b8800009a4bbb78894088087d3e2f0cc5521d2486774f192a5844c00029699dd3c64db100816643d7fa2f1a54cd551d1709e871b064),
  (0x4d572e454d49714f262e4046d32426268,0x2536000056c5f57a89b336450004820c99ff48bfa44e91735bfb99af0a000a670c2b1d4da050005130f44d292768140014be410af7334226000144a000041a8087f35a92850c000294f9b37062b32b55f2a1920d926a04d5336450004b88fb2a936450004a8e3c5cbd513088c0002b6000080c80400020a404e91403585e00085b50ec992541dd9991a22aea4ad2ae9f459),
  (0x414247291925262e6ba78eb196d8918a8,0x5208002444732c4d29040012cc88c4d1280000926224a8e43322ed66c8aa996993449efc9f09218ed8edb24ca60e1cb9a63600000da500d100e6be95ed9051800001032020006d1804000213c05ef70fedf3909af280024f05e0000046102a8dee1fdbe7226bca0009341000024d04000117c0f824a891734328892000009e8780003757800b49b211bbee0e83152800009d85af0a000a500000a510003756800d08d908ddf707418c0000272160000dd5600250add062654ff28a000080d0100000a11151d8cbd4fd2d1e71),
  (0x186291e7945e2646655514ca4a9a7,0x9e0ac1a7080001190b5ea0008c84e2a06e914800004d8e38927a8c9af3500056c2c5a7e4c4431564e7651b4c7b091ee254b091ee267a5ae9246c247c8952c64c00014b4b091f22619128a8b29259452ef4c5d142603a28),
  (0x56a4a9932866552a64f2598a55a97,0x4856e76e8b235c24d1514d61d421d87514e2934a414ab0942c012015b38fc36e2cc2d200de7008b6bcb509a6b08a10ec228a1b8a1d2cd11e77250b0048056ce4a9131b333241b1b5987b1e3daf654cc78f6bd9),
  (0x3c413f4022734bb6a74879cf2919778c8,0x2709b4261d19a1123e53921838edd0c54c53921838edd0c642c24021b0760382d0481b70800011b0b5ea0008d84000113837135ea0008c873842a952000045c200002696bc50004e8b5e858a9009d11c84dbad7a80022a1000013a000026c50b0120136332a4afb1085809009915bf56935e28002796bd0b152013cb7e6d912d7a162a4026990b012013480004160a169006ff80562290b66b333139cd6599ef9ba480001028285a401bf20178807ac92858480406080000528001bee012f0f90619),
  (0x42b8f3c9f410d032992194ead6337,0x26ffd44247f6d4e5b6b4d42eb1a96000009b1b1437544c00068b401568034276450004a8b5c7e7d256610cb7a25b228002445ade2501cb35976b495a18e0c484ab5962666d685110703a949267a8029799457ec2f6354b865bba2c2f79),
  (0x6969e3a6197fa186d4cc448750247,0x48b77c126ebb95200011cb7c69a38e10e423345ac21313cfc4540b58426279f88d0400087c1d84d7940012682d0000043a0a2626bca00092c1000024b064000021b06659422dcaa898000028c56a016e90c01567e332690c3f5000009f168b3f1b1223ee556b362860faa526cec90ffc39759),
  (0x78512b293c216b78a26635354c361a2c8,0x4678000276685c2402290699cd7da4d142e120113831e1010928cc2288dd90bb460f07a68200041f03a19423046865100001210a1604804843b1f9489242c024028c5800008320661b390aca1604804a8b5e0a000ad00000a119162a8585176993142c012015af56148a66e7e669b0a453363726718d6e548511800009246b84e1abc5295a2709c3578a6d538e899a0cb22f64),
  (0x525a254a262e80db6c342948753b6f7d8,0x485802402b5ae55560a333620006a4c0157f43e0b94c9e02afa4a8100014aff2aa9f6599de178d6ca55b26ba00b99842c12011e822085a401a8900621994800004c8c65800026450b04804760800009f142d200d438020fa875af0500056c0006a140119d7fa93170c9e12068326488ca216990b04804660e0cadb4a440008886485c240231073a293c969ec01324a38ed9a32c00013ce21609008b410a2a6946780002699a1709008ac13e735f692),
  (0x158b8527669afa3cc5629696e7229a2096489,0x21cb6fecfd91edd8cb407d323001d27a0830230208001042028dabd0e890e4200004410200008c2050b0480461030400081f01d33c6e0a82044400008fc16bc50004e8d030000040e80a267e4d5ad086989000023d05af14001362000026c400004c20a16024026104000206c052171401798dc8514d7828002b5b3140013239380004760d1d8f0dcc82cd54e9c66d050004f33a600002a9a400023905b0dc54055f96ad7af2334d1cc6267210be8af79d8ecde380027661000276700008d4176dffa0b0b3541a5919c10b01201370ce863e97c68ed512ca1fe4cd32fa27e295714000014480000518bc7e1a6ba4aff0e6c8b9465e9b18c3a3be1b1b4bbcc34428de41b22),
  (0x531572591393ab66690ab5c55fa67,0x5fd85206530000232136038a0b29a99e36439a6c365b6449000009a5ca9f296b653100013a7b5ba948854c9c34c80648ea816f24a43760e6fa0a0e6552fe88d7d181243341043e324ca98a8054a6282a10001ab9004d0f3a219b2bdd24),
  (0x42a63c3330212932854c9e0caef97,0xa435ed8922494dba26642c12011308d44dfd42c1201110d144dfd8852ca53100013c9f4038d4c40004d36b9160123d2a694f5985835a4daadcc491627d000b31400006b7c017b5650ac0000111820006b740170d16648a8310e70f6292c9840009b17ea0a43732ce500000513308001323ae10b4fa74411),
  (0x60f36c01e46965c9152a44c922c97,0x2b5f9487153ca46b2690f3826446169006c4401588e29e4a490be6321609008c41882613b62f0d960821601201490c82bc55408000a268080014e32f39e368100014b404000a51f731002642c0240299c114775234913f49d0054c2d9906175cc49bffc8f46694f000028947143f52a60000528f562cac9),
  (0x4aa4c9e7a824abe76d72e4cad7197,0x9bae51144bdcb06f5c66f122f5ae4e264cd8a80023e1f26a250779352a000004cc2f12b132521c952eff661020142d200d92802d376bfef594ce980000ad91a2ed7fde02918ce13d4d4e4633835584799e452e86ca13c411ba34ba2439c123f32bf374),
  (0x373f44468320731d6719252413421d378,0x1327162baf3b08879d97b9dfe59e98cd7a800221810c0f8430362a000882051f1000012082d8a80023f050b024024105f24e0c1cfa9653c0000a5194f0000282174682c9c3deaa53c0000a594f00002945ea6aede306ea3fb944a93e57bf90b33d4aa53c0000a573d4c1d88979c54000014cbd584d),
  (0x4019193625941e2124403d351f2424248,0x10001a10e0014e6a13f39a888ce6a40000279b1477527d7706c99d300004ed100004ec6980002762bc73ba469916cb0d2b112862424a8b39330001a0ea0014caa1460001110bf32a8a300008f1ccaa4408a1fa91c913bc9d0fd1fb996d9edc399),
  (0x484d8182b0b2422529434421242e3e3a8,0x3d67e55428da84ef71bc22000034294002858518000441031400047431200045e0bfe2508c00023f06280008d86240008b417ca53c0000a2500001190800022b0580003427c002578a9530000296900008ec1a200022e1a100022905f139e369ca40004f8e8a9ba87ada77a4ae494e612664000086f804c4dfd5020002965e76c664c21743249b67b429660000472a5d4a680008a63e01cea680008da3c039d),
  (0xa5689cd3b2cf1bd2609183c693b07,0x400068638004a26f4e1b30b0900803c0155a2401a94da9948e914035cc2000e0a654ed241b75ea0008c85ca942744c8ad67b54ad67b600008750160000d0b7000a76511f3b29676552a4769b54ec1316cb3441bafe646496f39383b172),
  (0x75264f2f736e687053124b64828a29468,0x14a000110a02d914001230fbe7412497d7ce824a6bca000971594cf33acd1cfd3f30d699af280024c580003437c0029412d14a00011ec0b645000488b7a825a52800047902d9140012cb9412d42c6009d22806b9e400182d45044ec540011982db21a77e59bc262109100012d0a3ec45a4000027c6440004ac243b622d4e8c000100d00a0001a19e0012b624913448000402e00a169006eec011991f48b0cadc8fa42866000024611d5d05412),
  (0x294c27303354aedfcefb56a380bfa92e8,0x376a6422d4c858480409e00a6773451c63226649135422a65526bc08141e73f335ea0008b205903c59ba135e500048e0e81c00001039008001a1f6001428b3744d794001228200004ac2000048a0800040dc02c0001a1f200128b37491af0a000a2650000895016c8a00090c1908001290cdddef1e4a53c0000a594dafca000a59c000224c05b32800241066200049c328925f6f6ccd9940012f0b629ff69e652800044780b6450004b432100024617bf61675aa6225000088d016c8a0009585bd7eb0892000013cb5e280027994000222c05b2280025217c5ee88596bc140015b0000406a00a169006f64011bb5526f1a5632f1fbe179),
  (0x909d323c90a42148992eacb9fc267,0x2494000231405e2ecea956da8924c8d11d15254d11d1526000045e808001a23e0014caa29400022ec05fd954b2500008b90178b97a92da8764c92a0b28cc8f11d072492aebd8d98000115e0340001a222001482a29400022b40644000498bfa0a94a000115603220002445e2d3ea42c2402055004000dfc80256d41726925410459),
  (0x2110c4c290c898465e43c114eac29155485b9,0xa6200026447e04c6a620002799ee46404c654f0e632afdc61cee99349fa514fb0172544fb01726e82b8042c12011e83e2a2d0800011aa034481c0000689b80050a2a2d10000234c040000931000024e10000245050b024024504000d13500093feb8d2c924a00011a203220002446420004942f7ba8589fd4a96700008cf019900012ccc40009185f18b6b65126e691000124befbf6285d729900012af664fc27c5508c00008c901b042c09009584000d12b000a5f33d2452800046380bfc238149ba4),
  (0x262e1989cf2b295d5abf7ea57c5392728,0x16b40a8b99235fc8cd755336d7349000020ab0050b480344f00242cbfcba0942c02402950b090082a401000344d002858048053284f0f1e9d990ad4fb23642774bc6c6990b0900828c0141b53d77d942c24020a1006856a7aefb3000023cc05af140013a340000424c0200068aa80048f35d249c00023c405b314001362d8771fb92a56bc2800296700008ef016cc50004c8d21dc7ee4d36bf4001170b6628002798bbe2b95940006876004afec3ee869d78a0009d952685f02402b581997d04e226e6610b0900824c0100034370029054),
  (0x871f19842b2f291b1f8f2e30549353298,0x800002899c000224a019840009f18ab3ba77267226f09e7521600900ae4e914035e42000e0b928093474aa68326633997d161dca34aa67e566706caa4438453a8c8c00015b0000053200002661443ac4229344b8798ad2ccf8b8796674cc844c40004e8a33ec66895280000533310001362858048052d33ec6689800020b500466d069d064a49e107da9),
  (0x269f4e2e06b53d8c724da014e80160cd826e9,0x8e914035e8e000ab0a0485848041de00f1803bc00178012c2826bd40011ac0d60270082008eb0a135ea0008d20400011a408000229404000113f00a1609008a501758510000227a016bc50004d42428000043740258000068cf800504b0a4000089d805af14001330800009e400004cc200010db0080000992050b0120132408001a33a00127ff5a9af0500056ce000113900b66280026219840009a69144a722768280027c681000275b2fad766198000113500b5e2800274680003465c0024a096924e000113300b66280026c5b0ee8d4254ad78500052ce000113100b662800264690ee8d4269b5fa0008b205b3140013cc5df1f84ca4bfb1007ea51f2fa0be57fcc0000894804c0000219201b810b012013b8200068c58004b2c9c000224e019840009885f16aa),
  (0x1d4843202533181e27512966262e68bc8,0x160dcd34a640002697c785fb129900009da4785fb1317f2824916e6451b23dbaf03ca00f32376513e7127a44488f34929d3000015b2392a44aacbbb6005eea7a4500d1b10008c633430e25399e3c79f2c92edbb7841298e914035e96000b1c1cf4169008000d25c008001a35200142d200d25c0098f47d8c489880),
  (0x65eeebf6ee95ab5c40962f5210c77,0xa890eedf17a9200001362e80a0005338b5bf55f64b9740280015b0a1cc29dbf9844f1f51941847ed98c2bb87c9a01a220e7bfbd9d0a68c64f0429aab24f9cc7e085218cd0c8838e66bc290789d028001362000049c2c1a852740500028943a4500d1cf000884d9aea0a000529ed13390983f33e49740a0004eccd5f5349),
  (0xaca899e3c4cb99ba50c1e409281f7,0x9f06b8e9f140474222896a444d62cb898cb2934c312d0aed0813730a26d30a4a1e6ebe0d71d3e2808d169aed659349451354a2940c3c9d4eb13ca4887a9016cc748a01a3d6001109a684f909a68),
  (0x972e5330554d30334c21517fa11e19238,0x1000009a6300008886280008f4178ca0e8092e46eed25f02e9a500008d174885d80ff493dded84c3be528000448cddfa74aa2739800011982d305b4ea3247bab2631e293f65f1ea15c398e91403485c00218030a402074c4000049c22000004bc332000013e38c3e0d71d3e28089c179bc54e88000051300000508be0d71d3e28089413467b5562cf498c530d34d62d309),
  (0x202a2971ee6b90ce8a4b82a85f6b87ad8,0x8c69a92487d40cac4ca8d5032b1332c0b80748a01a482001b4070595080001148200008aa05d0a00045209d2280691f800400011ac089e9cb7322740a0004c20980401b7ae7f3524843a6500027e19880009885d6f1665dfeb952ba0280014a000014cba6500027a19880009f1a55e2ccbbfd7323a6500027619880009d1b557fc25fa0114d8c0c90a5a3682fe319000004c8800022481899874a023dd88a963260000a5000013c800022381a14c3a5011eec460000445025a7ce69f080d3145000110c0b1557a4b2e9995051888c00022a18a0002208193b561eb275c946580002799400022619200023f0632b84b66f10422),
  (0x642b292a69744d672e26651a9a2629198,0xb1ee6c4e9f14044e0b84a8c929763f2eef336e034f08e9865f9f6a8cbe0d71d2f1404b8a4cd0ff72653000012a2f835c74f8a023a15bfb694d0000931c8d807c112a680004888000051365550ef32897fa53ce34d6df5ef165ee6c4e9f14044c2efe833eb698870ca200002593a4500d24f0008001a49e00118dfeb4971e197849364988543371a8e8),
  (0x1513c4c2e8ea084223312096eb240164ac359,0x124e3169a894a7800014b2b24179599a41720a0c9b2e923f48299ee6c0e91e280a25af0a000a25f06b8e91e280a250e9140349fc002000693f8004384dd7b9b43a478a0295b40a000a546a216293062abe1296a8294931c0f736074f8a023705525944000048a0bdcd81d3e2808d41909c0569000012182d785000528d0f835c74f8a02330562366f4ca6bc1400154a5100009041c6d0280028c55aa868ad4a9d7828002b66d028002846e13ef84dbf9a64000116826c93e09fa9cebc140015b6b1b53de8e72e79b09b131611),
  (0x47184a0402090d8cf3a7b9e96b1571e5487d9,0x295d014000a5000013cd0a7410e7c49e9b51800004d26c088db36769767139badf08ae894535f9d8c9735d78cb6ad2624d84d75e32dab49895b03152180a7eca8cf736074f8a022d816bd400116c0be0d71d3e2808b605b00e13a0a0004860b60f71d2f14048608c0f736274f8a022c816c540011640b6e2741400090416c1ee3a5e2809041000024105f06b8e978a024105ee6c4e9f14045702d8a80022b81b54a4e80a000512d83dc748f1405128748a01a52a00100034a54002e0d154ae80a00052b60f71d23c5014a000014af835c748f140529d228069498004000d2930008000051434154b35e14001462c1d228069488004000d2910009807105a9f06b8e978a025214c000044f0200001422f1442fa275e0a000aa5af0a000a664a1627fa33af0500056b5ea00089605af0a000a25a9f3b64eb3f06b8e978a0246100000a50f9d7cfd9),
  (0x12476595294d291e254929262e444a498,0x2b0389d0280013a342953293a0500026c400004d8e287b7a80000289740280015a0006960800642bb5b24b1c5299246674ca0004d23b04ffa24c72ab895999935f6d2c50d72225000005130114c80f5915c8473114c70ca68764a3542a3cbf4c00069568005e14544c0001a55600119f269200000991717845312),
  (0x1d0b056351d4690c8f491446a35148ac563a9,0x7b660be3693088c7b045093b2579cca4f152a9719a19ac15c9f59965b4beb6233dcd81d2f14049c2d794001270be0d71d2f14049c2e0748a01ae580100035cb00256544f736474bc501250b64500049423da47e93dcd91d2f14048c2d914001230d1a234ca4ba014000ad6c1ee3a43c5015b10db25479459d7828002b6b76b4b7274ca78ccc8124be5598f5d18482236ed6969aa995b1cf256656bfde6312a5bae4f8bdf8cf11),
  (0x131b421e291f2f95eb913935352a4f268,0xaca292374a2a95af0a000a5a69459e61e4e8621428d833329ef9a270b05c5dd3248748a01a5f200100034be400343c4171774ca95f06b8e91e280a53a4500d2f70008001a5ee00100000a31a04171774cc748a01a5ea00100034bd400240886dc0434a46a9ba135c4ef2a1b1eba14a11130d8f4e1a4c88c93ac7ae72529e000052cb4907ed366b05d773b2),
  (0x2b3326302e249069161613171b13121b8,0xa712bb400a47d816cf9c1de68058f4b249738ab29b6d2a47156536da66041c1b7200001322000027c5af140013e2000026a1ba6bc1400154a0001a63200119eae9e5e8a743b598526d9853b54b0dacba909751f4e53d),
  (0x14b5d210f2b0ac6629580ac5633438bc92339,0xb811c7bda66bca00091204900e9140363300200008ab010003633003480599454281d228069a18004000d3430009c0d0cca4000026c400004cc2d78a0009984e914034d0400200069a0800400004ca087aa36129af0500056e423ea580266933a989b14c24e41909a3b9933a986334c435e28002644e914034cdc002000699b8006c0424fa4c958e33232a5b40b537d27d806177d3fe6a0e914034cbc00200069978004c03403a590958df9f328000028996d02c69349f6018608e379),
  (0xaa482029251e202985ea46492f19864c8,0x4d785000518b0748a01a6ce00100034d9c00220195535e0a000adc849c43b4a1b8d12ecf8fc681957c65750ccc8504b54b279c927d1d7c32d99d014000a25b07b8e91e280a25186d3057405000295b07b8e91e280a500000a57c1ae3a478a0294000028468a60b3a0a0004b8ba2bd7d4e8280012a296148325116165dfed4d55576ba014000ad6c1ee3a43c5015b37d997549d7828002b6f20ce63d9),
  (0xc08c267f651149a4910898522396e8623779,0x5aac5e8f5c77d89bd2a93a02800144b60f71d23c50144a37d2aba0280014ad83dc748f140528000052be0d71d23c5014b47a559af0a000a670c321d4da05000512df44d992768140014be2b4b5a3368065f1294aa9f1a65dfcec983d3570012942741400092c16c1ee3a5e28092c1580e9140365d00200008d501000365d0024c034cb2f1fd913a0a0004920b60f71d2f1404920800012482f835c74bc5012482748a01b2d8010000469808001b2d8010000244404f5c44cd19e49d014000a25b07b8e91e280a250e914034dac00200069b5800541a20b2512716ae317405000295b07b8e91e280a500000a57c1ae3a478a0294e914034da400200069b4800400002861a020b2512716ae31),
  (0x373a5d3c3a0a1632bb487429422524178,0xadbad3c43b0044633273e6451718c85a401b488010f783c90e9256b6d554610988ac922851ce57131be29057c800004dc220fa9c5ee6c0e90f14056b5e0a000ad7c1ae3a43c5015b0e82f402800152310aa386ce980000ad90b004805528ed537e4a2c9439436767d00283220be8199f2d47684c9131d60cc3d46a),
  (0x26262e8526262e84dcebb129904a7e4e8,0x955e4f5a4ab24cae6593ebaeb2065a641d695c036af00285a401b5780110d3692ab9e4fc956493e95b28d757ed9274ce8140009d16c1ee3a4f1404e8d0de3ea4e8140009b16c1ee3a4f1404d8800009b17c1ae3a4f1404d8bc585d740280015ad83dc74878a02b63a4500d3b50008001a76a001c68db4fd49d7828002b63a4500d3b30008001a76600141929fb36c8bb51c63ca60eb4ae01b4e80142d200da74008494ee4966610b048047a0ad91349af0a000a2510b48036990021e95504b68140014aaef0c7d9d9),
  (0x2b148983a0544f0ee212898c4486b12c4c299,0x1af0500056dec83ea700dcc890323c4f377d11c002321c087a8934264702621ea24d0722f398df13a050002745b07b8e93c5013a3400002368141d695c036cb00285a401b65801281a32740a0004d8b60f71d278a026c400004d8be0d71d278a026c400011ac0a0eb4ae01b6480142d200db24008000098c10b357b9b03a43c5015ad7828002b5f06b8e90f14056c85824023481199c5b2acebfa09abc2637d67a4500d3d3000849949b4f2398410b04804610298d49af0a000a1121075a5700daf400a169006d7a00400004dc2205d6b5e0a000ad9567641c4d5e18f82b224959242e9),
  (0xdb3bdf0f23e91042246aca09e451089032869,0x24905ee6c1075a47ae0295af42c2a40295f06b9075a47ae02950b00900a542c120112e02748a01b7a80100036f50028580480504282c658000091c142c120112a02748a01b79801c00036f30028580480538bc959522832160900893013a4500dbc400800005120006de20050b00900a5129db5b0b0240243040000295075a5700dbbc00a169006dde004000028c428e5304c8858240223c04e914036ed00247436a8100014aff466ba2623ec9a24a0dfcca3300001290ba02800144b60f71d23c50144a216090088701a1a43ea9385d014000a56c1ee3a478a02940000295f06b8e91e280a542c120110a0200001463421f5910b48036e1002050fb5410000a51c4e1648989526f8947e8af98cc43e06ba014000ad6c1ee3a43c5015b37d17fd09),
  (0x368f93ca9220e4823f15a58ba3f4e094f9779,0x8e914037150026333924a36bf189c3adfddcb1ff2a3d00a00056b60f71d21e280ad9a56658f4016188c83ad2b806e1e0050b480370f0023199c92d378e0c5c5875bfd4da6c9546c1ee0aab1bb6e544dae50bb74fce113e924bf3018f84636e6055c5b4ba014000ad6c1ee3a43c5015b376612ce9c979d7828002b6d768bfe89e088b64a2e6b5859013190b048044f809d22806994013e00000d32802f09e0c4047c4000049a0800012bc0a16048049a0be485812012582f7360748f140512d785000512f835c748f140512800008990141d695c036f700285a401b7b80130586),
  (0x130b84844350a45629108985c1a0f0aa74b19,0x15b78355991edfcfbf095350d866ee96000009b19026e525d00a000568000051328a4e000c8ae18f5faa64db9319bd952ae4c66f6607a2ac4939eb7e8992756d82d3cd37a9f7443f53ee9083c4414c97b9b03a43c5015ad7828002b5f06b8e90f14056c420eb4ae01b8c80142d200dc6400ac64a8a1fb30b00480572748a01b8b8018000dc5c00bcaed5cff9e9),
  (0x3419d4426270d84c2e2e0ac52bc764dcc4299,0x1075a5700dd5400bc5700f3b3d370a083ad2b806ea6006416ead22000004e8800009985075a5700dd4400873741928bc243426600000a256e488c40029a57264fdbd40e6140c7e3324d9d7f8654a641d695c037450020cb2bc924c9e8ebed95227a3afb667b9b03a4f1404f8b5e280027c5f06b8e93c5013e3c0355274050002896c1ee3a478a028947b9b33a4f1404e8b6628002745bdd806ba0280014ad83dc748f140528000052be0d71d23c5014af7366749e2809b16cc50004d8d1dd806c8f835c749e28099170128c24af0f4562d9),
  (0x41233b602461bb6f4a355848311921268,0x298800098c1d09cb48d724fa26000013cbec105d483ad2b806ede005e2d9eea48926a6b4ccc0820eb4ae01bb5801709c5200001322000027c5d02800132283ad2b806ed20043ed7d493200013ccc40004e8bf4ec0ac9a6200026c74ae428766645ade1b428b3620eb4ae01bb080117dd694c40004d2fce8753253b372a466bd995f57a4df8ae64a31483a399),
  (0x308dc7e1564c5ac0b427948ce1b3ab8c86239,0xa594f000029681a98275127cc2c2d5dfab4822636b23d3b5466a6342c289ee6c0e93c5013e2d78a0009f17c1ae3a4f1404f8f07804b0a4e80a000512d83dc748f140512938000256817b9b33a4f1404e8b6628002745b0ffeb5d014000a56c1ee3a478a02940000295f06b8e91e280a59c00012ac0bdcd99d278a026c5b314001363487ff5b35e1400144a3dcd99d278a02645b31400132310178625b40a000a5944aaa9e2666bc50004d30b70529232f7360749e2809d7b570b0ffdd328340329c0000998508a26200026b05deb953800013108000052ba0280014a000014c80000518cc40004d20d1eb969c00009f123c49dd23dc9c949),
  (0x932d072571208892612eca906273b0b85c2f9,0x94d0bc0900a542c0240294000091c17410b14900a650b00900a64e914037b50028338cb72642c090091417405000289441d695c037b3002150be64a430661df2d59331d22806f5e0060485332493f337a7664442df5aa542c024029690b7d6c83ad2b806f4e00560b5a764a0eb4ae01bd2801a02d69d933dcd81d23c50144b5e1400144be0d71d23c50144a20eb4ae01bd180142d200de8c0088f29d7b9b43a478a0295b40a000a51c4e01f498841bb24254a6c0000aa50000097179833903ccadd3709a0852cd495adcf74c9201298c9b2),
  (0x466a4719b0585898264f4c4d4b4729e18,0x27405000294728538a9d414000a31a040005123f42cf7a828001423ea88ba4cd7d86a42c090097c100000a2c141d695c037cd002b15c6ae27a4500df2c00a0c4ce35b66442c090096c1381617d16a16012014a00004b20a16012014282833a0f6264154d191285812012a821fcd420333a028001470b0e09b153a828001450a4bd083dea0a00050c37b99859329b00002b6f53ed1260a4ca15eb34a78000144a21604804920ba028001422420eb4ae01bdb8015836c7a),
  (0x85a8cea2528950e04c149ac5e291da7ce6719,0x740280015ad83dc74878a02b6a400012ae02f7368748f140508b6814001422d9c85d7828002b67b9b43a478a02996d028002999a355b35e1400144a1600900ad82d65bec958848e68cd29e0000524320d002c2a740280015109020522e36536000056d408000a241f53ebd261600900adac9942a9645e33d6295329b00002b600000a0c1721b2f264456c5daeecdc0245e33a64781301d9c6e54ca6c0000ada54c0000a6528100014b0a3c8549099530000289a040005243e4b0c88332a6000052d0200028e1f0048cc99),
  (0x2711c9a4c201109c4c18100884c300a905179,0x528dce78e39f677be7235b9d1194ef743da2463ab58048f6fdaf49645445ac0247b7ed7a4b231e6f90d6db75e9894bc7251ed4afa4dc52dc47b1e8e9ec5171c8b8447b1e9c5e79aeac8d167cb8e8fe447bbe3a4ed32786256f1c9432ede912712e447b1e8c5b9e6b148c748a01b65004000db28029856817402231000012ac0800012b60285812012ac0c6400004ac80bdcd81d23c501462d785000518be0d71d23c501462c216012014540aa016),
  (0x59263381292343388530792b3826542a8,0x52ba4a000498dbfc0c011a639026df3284b0c00dea3f33a4a000492d849c74bc50124d74542921e9251ce2cc703a31a8b40000091419bebe9250211b09514254b29e0000518ca7800014e31d25264019928b912a39b294f000029653c0000a31b76bf82874d7a46f3f052a646618fb83639adfa065cca53c0000a58dbb3a6ffea6c37e8146b2),
  (0x450fc62392a8e86e3f3fb667dc34750570be9,0x20000134a0eb4ae01a154004589fd26cff23d5e874cdca52e633e43a4aef4a4b24b77938eac3940000144aa1e7c80b410443eb06e8102b53185abb35b3d44443abe5da57a2aa4c674140009585b07b8e978a02561b068c4e828001290b60f71d2f1404a4200004a42f835c74bc5012908a152474050002845b07b8e91e280a1121f06b8e91e280a1174940009385b0938e978a024e1309d7db9a94f000029653743500029994db07b8e9de280a6653c0000a66537c1ae3a778a029974d40009285b09b8e978a024a194f0000282196b66a6133a6a00048c2d84dc74bc501230ab3a415c97405000295b07b8e91e280a500000a57c1ae3a478a0295d2500024216c24e3a5e2809086ca922b366c74d40009716c26e3a5e28097194f000028c619d1cbe4a899d350002545b09b8e978a0254653c0000a11d2a482ed9),
  (0x2a2b2a103b3c6d294c2e141f8ccd632e8,0x3ddaf1a6e531fe3c7344ca8ec78e6899b858a500004a88f53294a0000931d18335d00a00056c0000488a22db51f097392a3faecf40280015b492a3fa8cb95dad626ed3595517078b2d242000004e8a0eb4ae01a174005c1e9a2c4a94000029974050002990000136283ad2b80685b001a07a68b1320eb4ae01a16400455e9370c996495c877a9),
  (0x1b9d0bc3a180f07427188d46e3a9220914549,0x443a3efc0553a4800004f2e8140009e66ecd2c887f2a64000269a4b3204f8e3fc4646667052b63b31a722295e17e49b2d591cefd2622a45ab239dfa4c4623a1fbf644a4f3d91ab2927ccfd717e4ee50b2e942898f84446465f8458c0319ee6c0e978a025c5af280025c5f06b8e978a025c78c80e91403563c0020006ac78004ac289ee6c8e978a02545b2280025463f3ebd2c7b9b23a5e2809316c8a000931788ce092a4e8000289a8f25476b59),
  (0x32854994cc6977f2e182e6aad49a7,0x29652e92866e892448a62dd8cd2a53d275865bf929570956bbb6cce8280012182603001f513a4a0004820c88000908476a67a49274940009786440004b8b171c594865263a5dace30c534c6654a5ad72b199529587cdb31d8aeba64463ec70e40995331c3902664c6be8),
  (0x466514942c4f26529afe764a53237,0x11ae4a024cc276524758757aa57405000296961d5ed6141d04a76425599a2332db6d1a4b90bc9424cb25302019b850446852000013a200002661224512d4000014ca00001270bc5a00e49928447e9ca9656e3f3fa033224327309524327309),
  (0x24444c294e29212b29615a8084352f568,0x2a117688d200001363961af684b5e0a000ad847ea079645b6e3bbad33645000498cc33a30590bb4a5591a6b798824937619d4e8ca9986753a334e01d22806ce54001d802c289d0280013f0f1e06bfd8c9221d3280013d0cc40004e8a359871faca9974ca0004ec34c40004d8ebf8da9b9a644cbbaf9027f2d9775f208ae674ca0004d43b2e58a6252),
  (0x1e10480489739a8283569f0aead24170a8299,0x4cb599f110ad62251d023f076f43818ad986e66993f93944f5feddd105c83405c67b9b03a5e28092c16bca00092c17c1ae3a5e28092c1580e91403587c0020006b0f8004880589d028001362d83dc749e2809b161ee6c8e978a024905b2280024905bf2740a0004c8b60f71d278a0264400004c8be0d71d278a02645ee6c8e978a024705b2280024705ef551d3280013ccd84dc749e2809e68f5357674c000056ba850002696c28e3a4f1404d338b6a4493d3280013ad84dc749e2809d7b6a45933e0d71d2f1404bc343a7526bc280028947b9b23a5e2809685b2280025a1d0c8f5b40a000a547b68c9933e0d71d278a0279500e5725af280024e1a0a140da8b269734487a9),
  (0x1e202e2e4a9c532e275133202c2b2e1f8,0x91a306ead72895261aff86f96a984060902b0a22000009716db374f24800004f2f835c749e2809e40000951b862ac132a50000498bedb6dfcc6d3702c6627d5cd1c6444964a5000049309c1573b46922e327256be79881521e88f5bb0d7b64af34bb636a531997e84bdccb8799e8),
  (0xc99d2194292c798b3632932991bb7,0xa680002799880009d1478c1fa9a00009a69880009b17b944b93255db8b331e31b4abd34a8928fa2bdeccd83dc749e28099868950a4000026c71075a5700d28e00221eeea000024e1599da9893b2280024a18f1097ed9800009185c20a226496e142f06b32dcf7497601d924a9601d924cd914001223a9d4),
  (0x2129671923ca6cfdc77b3150847370828,0x9ba0dfc942c7c4c446642d200d2e200200004b2b126a55f6768fecf3ea4cd7940012e83d03e01d22806b3e8004000d67d000ef005d6ed15060104c0d9140012d82deeb769000009b100001310800009f8400004e20b5e280027e16c8a00096417881a2129a00009919d3000015ccc80004f8d3100013d0a51e4a83983328400027468200027619fbb5da136a69c5dae3a34d3410001370c5e14b9d55362835e280026a16c8a00093c1f8c78c494c80004d33100013308fe3c464aca64000276620002621a3b1e2325662386bc50004f8b6450004920fc2c5224),
  (0x96664f74891324328521984952197,0x144000132830f49d6e26e3552935e14001422438aa9aa20000988646d0280029947ac5b813e20a965b3e2082eb332c4366c4917895ce0cc78add24f4d112521e280833106594a6800027461a076ea6db91ba93654ef11330af9b4),
  (0xa4291e212b2e1e26238a46976d4235308,0x4f9b5c749e2809d19880009d19c00009a6c0581892dcaaa862663cca3f4a434eec954b1fa720193eb6e04988a66b63df48720ec684a920ec684c748a01ad6a00100035ad40024e005da7d170304408cdd074db240000274400004c20800009bc121b824cc91d29b191af0500056c1b02bdb0281ccc8b568dcc3ccf4236b46c84f68f118eb1a22f2f72),
  (0x26243979a1212918d166242124f4abe08,0x26b7452e92b199a9d998000094501320a4800002645f06b8e93c5013222073ea84000279a41ae3a4f1404f3440000a58f9d91d9357a3a2123e9269660cce900a58000026c5075a5700d38a00285a401a71400400009360421daea000024dc0400004c884ed4249af108df598410b00937fea19cccc3e0d71d278a026613041d695c034dd800a1690069bb00100002488107ea48f9b5c749e28098866200026219c00009916e7cf5aa57c1ae3a478a0295f36b8e93c5013e33100013e33800013cd33e7ad),
  (0x228783c1b0f0ac5cd4b8c590eb214b1550839,0x91af0a000a27442ed4b935b131ec374d52c374d9cce86d25dbfc9c5590fdd9e49f2d350e01034083ad2b8069e700142d200d3ce00200004bd02f14d8e9000009b100001350800009f85f06b8e93c5013f0800009ac141d695c034f2800a1690069e5001000025d8105363a9f06b8e90f1405529340001330cc80004f433835c749e2809e867000026462f39b0527e0d71d21e280ada680002621795c5ac2cd420001390d20d71d278a02721a400009a63de1ca1c33b021413d2998081075a5700d3b600285a401a76c00400009620454a20924f835c748f140512800004a680800009f842a510497d1ae3a478a02968100014a3efe6893d9),
  (0x23191e541b232d1e2b19262b2e754a8b8,0xa5759e09b5696da36c32626a1410b480350780087152c5e71551335489d9e4eed862e4cb2da5b53a7752c9b269018e94bfce301942db3b732e97813c4e390e66bc50004f8f085a401a7ec0041fa9210d98a0009d16e3f55280000532d785000532d98a0009b1a63f5),
  (0x318743c6d821ed3429158cc982b160e8902a9,0x29a00009e5b31400133c0fb9548f56877dcdd649b870082a042d200d45e002d124a40000274400004d42000027e16bc50004fc20000273050b480351680083c4e3c948d7828002b9c0000138820f0ba139999000098866200027619c0000991a3aa2881a65c9252aaa530924a552aa4f24d55d4ca5cc85a401a88400465c5a51f51431a329efd8fdbc2987b922bad025c4661af1400136229d9d241513e95b2),
  (0x873c499e664419463d726642481f19238,0x1410000a66810001430d100002965156936000013283a3116a4800049780eb40a493650d785000528cd00004c20b662800274818bb55420000a2681000146288ab47b408000a118b9bad9338acba8000092501958b812656c06221ef461b3631340001350b66280026e818ba55420000a2682000142288ab45b410000a662e6eb44c8000048d80cac564d1d8b84099c4a9d2d562b149),
  (0x158a43c21328644c236a475594232180b8c69,0x48d1f867a99f827f154d4cdd647694889321283ad2b806a6d001588a6b6feccdb48d24e81aa812a681aa813430000008da401e9003a4500da8b8003ec00001b517000429bed1540d78a0009fa07d00000092b804e914035dd40020006bba800400009738045ba1ab26491830f06826800027305b3140013ec0b62e7ec1a3d2a500000a1100000a084000029a100000a2c16bc280029a19a00009c416cc50004f903485cfd8347a6c6cc50004f7031bef4e1e07ca84000144d28b93e2cd0c6c468400014b1275a53b71aa4c642141af0a000a2866800026905b3140013c40c6c48bc23df2),
  (0xb6a29108922084527710a2c5060378bc48219,0xa500000a65d014000a716c1ee3a478a029c4000029c5f06b8e91e280a71749400094416c24e3a5e2809441a3d72c8e9280012782d849c74bc5012782f18535ee6cce93c501310b66280026217b6a421323a4a0004960b61271d2f1404960e76ebaa4000052a3db27949b44852c90f4abb3a766000024305f06b8e93c5013c9bb72d4b5818e27a4a0004bc2d849c74bc5012f0d874c910cc20e128a2a44000009f100001350a4386d4000014cba014000ad48b576a109a25a294d74336294c79b358289292),
  (0xc88c3223a3e9b054f50289962c1a4e6c11b9,0x4dc39e9d2ce7344cd69569a6cd0a24c8e80a000508b60f71d23c50142243e0d71d23c501422e9280012240b61271d2f14048903370aa841294f000029653743500029994db07b8e9de280a6653c0000a66537c1ae3a778a029974d400090e05b09b8e978a0243819448558f46694dd0d4000a26536c1ee3a778a028994f000028994df06b8e9de280a25d35000242816c26e3a5e28090a051100e6f132e80a00052b60f71d23c5014a000014af835c748f14052ba4a00048302d849c74bc50120c0bdf619f4f5363a6a00048102d84dc74bc5012040c21de44f36544ce9a80012f82d84dc74bc5012f8317d3f6b5f4ca6e86a00052ba4a0004ba0b61271d2f1404ba0b9efece1aea99b836e7bdd274605846de6399d0500025705b07b8e978a025706e07c1ae3a5e28095c13a4500d7ad0008001af5a00127cd97244f7360749e2809c85af14001390be0d71d278a02721900000473a009d22806d52c00100036a9600083e6cb924843a028001410b60f71d23c501410883a4a0004a60b61271d2f1404a60b5eebf0dded2),
  (0x9f2b298b6d263e86643e23393a23499c8,0x10000053283ad2b806ad500100000a2411466ba26767ed1888ceb36e5036a674050002821107041d695c035678008c034a6c0000ad9318000025305d319651064cd9db0000093c19331f69400012682d849c74bc50128c0ceccc6dd84dc74bc5012840b75b6cd89e8050002b69330b5fa73b1c4c000048a0ae31aa00002430653acd56b32ba934a78000144a10e6aca94f0000294000029400002997405000299a3565),
  (0x19a24fb10459bc526f37890944d18898b4479,0x126c0cd2453127dcda1d23c5014ada0500052ba1b3e8f8b3231603020eb4ae01abc4004501c0a2aa500000a11740500028440000292100000a04141d695c03577800800005030340515b1d014000a65c1075a5700d5da0020a2275d00a00056c00004b7c021399dd25a9ddac6fb3112083ad2b806ae7001d801008ea4000025b20100000a3842722ca4c777bdb2cd080002961ddc8f57b32000012d30083c7e092a5817ed3b9ecc50b6aec652800025f0676c007a09fbcc00004b2c02411d31a),
  (0x284e13c971d9249078906fb055fd1e6d7e659,0x23d5c86e2b18d5d054ec67b9b03a4f1404f2d78a0009e5f06b8e93c5013ce1d22806c128004000d82500088cda450b751127b9b33a4f1404d2d98a0009a51919b48a16ea22f7366749e2809d6cc50004ed3119b48a16ea230aed2185f1b1312958ea7fc30f8a91dc54a4753fe187c548ee31d22806cde004000d9bc00816002615603a0a00049080b60f71d2f14049080a101f200748a01b02e0010003605c002890034b1000012a40ba0a00048f80b60f71d2f14048f808000123e02f835c74bc50123e0200004bdc02748a01b02a001000360540020000490e00964f7360748f1405042d7850005042f835c748f1405042200000880a00400009214013a4500dad98002a800006d6cc0010d23a014000ae5b07b8e90f1405738f835c74878a02b99400012940ba4a00048d80b61271d2f14048d80cdf05653741a800154ca6d83dc74b78a02a994d8000154ca6f835c74b78a02a99c000128c0ba6a00048c80b61371d2f14048c80ca2a6ceca6e8350002b6536c1ee3a5bc5015b29b00002b6537c1ae3a5bc5015b380002508174d4000917016c26e3a5e2809170144490ad927000049f02e9a800122a02d84dc74bc50122a0308920fb361371d2f14048980c5cae3c9),
  (0x2609108d3438a48826121ad6f023d9f05c2b9,0x10001b08e00110c46124df5e3fbb33a050002645b07b8e93c501322434d5293a050002796c1ee3a4f1404f200002797c1ae3a4f1404f26080ea74ca0004d2d84dc749e2809a69a9326a4b7bfea3ca66000360ec0023883d26c786a292519bb5799a32c000131088000023a1343be93a02800144b60f71d23c50144a467800027c5bde79b64ba0280014ad83dc748f140528000052be0d71d23c5014b19e00009d1a3bcf36c99af0a000a67233c0001363ee00c3d65af0500056c0006c1680045fd0be7cd232f4913731cc345ee4dbd2),
  (0x54934b8d552e222a11acfcde82223f248,0x9233c0001310d1187d97aa58c9800029633c00013e200001463487d97b467800027462249424ba014000ad6c1ee3a43c5015b36255db7eb346580002645f03fe6172979bbd9bfcce687497a123c4a925506650d923a028001422d83dc748f14050890000026105a6f154ae80a000532d83dc748f140532000014cbe0d71d23c5014c800009f868378b3a02800144b60f71d23c50144a3e0d71d23c50144800009e84c54ed7505000295b0a38e91e280a56fa4ec11364ac510d40000144ad8b6f0971a2e47d9),
  (0x5124242b2a194a662421291e262624cf8,0x23460000a6649ea4def93a013bd1b3a00a8ccb33b5d15886ca8cba2b10d9a84d0a519300005338fd0b93519300005120000144dae4ad848955de90cda1c82048fa55bb3633412aa3a4f702f592528d01ee4c88d03bbccd19600009984c2a041d695c035ab800a169006b5700101b4f824),
  (0x74b95aee34a72760ba164cc8c9ec7,0x144cd763e8f8f549ba6951122f30ae2d12c7495078a5535f9a32c00013ce0000221c04149ac92519e00009a5faa563d46519e00009da654ac7a8cd11f7c9d648f77d78392d2a56faf0725a6740a0004dc24382c9d328001350cc40004f2af70a9d328001330cc40004d2f568351ee4a024cdd94a3260000a112000011c4098757a),
  (0x128a4422b14a3266f55ba4c5e95440a8422a9,0x24d09dd3251b2acc0bd99416a7894d914a8ee5915c4add0b4d19600009d1a0c0000114a02b0783cd37da519600009b100001362000026217c1ae3a4f1404c4200008a301000013482000027a1179f11129f06b8e90f14056c67800026466400027c6706b8e93c5013e29477fc9860cd080004e8d20d71d278a0274674c000056ce277f7d69a99f06b8e90f14056c6980002699c4ed70dc9d31793da3fbee6c7c1ae3a4f1404f2000089901f03030278e494c80004d33835c749e2809a47eaae44264b7ed8a9fd4c1f896092c93f785232),
  (0x3cfd2b09e854933b0d621524d4677,0x2e1b20d488000013a290ee3520576ad89991114a57d99e81400098c15baed4b13181de0924d7fe939ecd1d14b043a9d40000144b6ced3f49a58f109d6198c1333090ec2859c66607ea4843b4096d5280000532e80a00052d34096d),
  (0x2129212e3cd37f9c7a2e7c3a484d4e368,0x28b969e243923e6a299aaa52e893fdcf0704c5308481c13038c929000009f100001370800009941740a0004dc20000271045ea9304a7402800152284000009bc107fcc54ccce00004d8cc80004cc3310001308347563b03ecce00004c8cc40004fc3534ed7e2cad3a84f170023cc00002745d0280013b83373b5f8b0f4cd8bbc9edf4d97310e8140009913a64694c80004f2ff58ed02b2a640002697bf734ac1a5ee3b93fd62f11),
  (0x868e3a933427e9972b74ca8a2f247,0xe8050002b6439947a3f38d3526323000056c27179c4a73bbd942666a2b35465800027e15dadfd51319600009e8644eb81f668c980002946800004404020fd52468c0001462ef3b0f68d180002847d8ddbc9e8050002b68d18000299f5e5c12600001330ca457ddfa6633c0001310eaf771af3a6c61f55156a00000a2400002846dae2689924018b99),
  (0x504ad46682a091327322a08a4502208448439,0x5193000051294780000225e010000136a02f0387464c00014a000014a00001462000014d0ba028001462000089680400004d9808000051a0d0788b074050002844000112b00800009b10158064d5410000a66810001490cf89e2fb2169006c2d0010a509393e009c2533464c0001462c1800002246010000135202306a923460000a11a040005042e89e0fb50200029c7d8decc9a33c00013b82e9940009f205af5e60527a6500027b81d15b941d9910b480360f800854ddaa0200052cfce6f089a202ebc938eba8e8cd1930000518b00e8a),
  (0x4b0ac5d2b80dca708d438a4c62c280985d009,0x14ad78500052bdcd81d278a027e1a35a68690cc335cd8f5d2542dcc7d5fe67b9b03a4f1404e42d78a0009c85f06b8e93c501390c81d22806cb08004000d9610008d363a4843a0280014a2d83dc748f140528d0f7366749e2809b85b314001370b614d8ea940000299740500028c5b07b8e91e280a3100000a317c1ae3a478a028c5ee6cce93c501350b66280026a1a429b1d9d014000a116c1ee3a478a0284487c1ae3a478a02845ee6cce93c501330b66280026618887c392ea0a000532d851c748f1405323895743c6ccf7366749e2809f16cc50004f8f8656e921f956ba72ccf835c749e2809b1c38009e929710f410f19d98a0009e5ef1e9c4329bdb142fac8fefe6848e69a32c000132c09603a050002634046806e00e9140365240020006ca480070801c),
  (0x629952c481219d789d2a8b9dd382fba1226b9,0x9233c00013382f7366749e2809fc16cc50004fe0c1e8662c4fb9b33a4f1404fa0bcaec57267dcda1d278a027b05b4140013d830efaf358198c8c00015b050aa7898f8c371598c8c00015b000022ca0109bf7bee6c0e90f14056b5e0a000ad7c1ae3a43c5015b4a1a511323dcd99d278a027105b3140013882faf8db0c99d98a0009bc1b8149b9dd4bb4d1e8d79d33a02800144b60f71d23c50144a3dcd99d278a026b05b3140013582d84157405000295b07b8e91e280a500000a57c1ae3a478a0295ee6cce93c5013482d98a0009a41a420acf835c749e28099c1c3857baa464f736674ff14053680d1ee6cce99e280a6d0180001155008d623649f7366749e28098c16cc50004c60b9eacf404c8f7360749e28098416b7f56012),
  (0x69491b69e231e87c3c218f08777e23e608799,0x91d014000a116c1ee3a478a02844842c04804dc2d1b10c7d59dca95d014000a65b07b8e91e280a6400002997c1ae3a478a029942c04804d4340d8863eacee674050002896c1ee3a478a028947c1ae3a478a0289161a74017df117505000295b0a38e91e280a5966b244c55cae06363129610c9f9930114000014480000508c8240637b7246622ccdf1af03785a8cdf4cb1894523310e599b9e220040551a3e995d656c3a6254b3373be92e9fea3465800027106207b9b03a4f1404c902d78a00099205f06b8e93c50132409201d22806cc88004000d99100094802c728cb00004de0800009bc17b9b03a4f1404c702d78a00098e05f06b8e93c50131c08000098e0740e91403663c0020006cc7800400004c9c023a323000056ce8050002a96c1ee3a43c50154a000022ea0100000a58441a390bd00a00056b60f71d21e280ad9f06b8e90f14056800022e60100000a487819c9fb19180002b6210b480363b80084e22d),
  (0x3f64191e13192319212f2e29f357542c8,0x49310001322ed78aa5740500029662000279a6bc584565d5a27ee933975230f33499539d126352fe927e0139292962904a1333d5c0a6cd34dae04f8e0a68cb00004f38858240232e0141d695c0364e800a169006c9d00108f406f32519e00009a4febb2baa1528cf00004ed1d5d95d50a9aa0dc2e62a4),
  (0x2ec230512e262e2629a4718e29212f0f8,0x12eabdfe405cc858240239a011041d695c03669800a169006cd30010d26e9630dee71e6254480000508cf2a4110995ebf911c3ca6d87c80cb21ebfd100d5a63778c6a32b4bbf07654d19600009d1a34000011bd009d22806cc3001326a519e00009b19880009d871fe0756a8cf00004c8cc40004e420000144bdc8dc896f955da9ccdde9f844a317ee32e294cc5c),
  (0x83aac2c180f0603c172707842910c9703c209,0xb8740500028a15042c12011ef00800009cc141d695c0367a800a169006cf50010d3a014000a914210b0120135c09d22806d0280043196ccd2d94ca2d93a893263325364e9f789a5e8551d22806cfb80042ac4e8b8aa59321126c6af835c748f14052be0d71d23c5014cc92908ec8dad6be0d71d23c5014b255b258267333fda9580aa89),
  (0x130a44c295c098522b14d4154261493452ff9,0x49fb906132273ba6c8298bf720b4664e717c8fd319180002b67c1ae3a43c5015ce2160240278810a41411347ee43a6cc9d06832da66b7ee242aca9c20f564a68c9af42f54804e8b5e858a9009d142c12011fd008000098205075a5700da0600285a401b40c004152fea323000056ce8050002b9c3a4500da1300084e6ecc9a3bbe8956648d8326b5319180002b62eef64ed9721ca04ab4c50000023e20142c04804db02748a01b3dc006a0000367b800a16024027c812c),
  (0x14884531c42208562f0c8844951c5d3122299,0x26caaaad466b01a06247d1f78b2d99ee6c0e93c501362d78a0009b17c1ae3a4f1404d8b0748a01b4820010003690400229149ee6cce93c501322d98a00099166808da9ee6cce93c5013cb662800279d722ce26569544ebacc66cd7bae6f98691da4df94ac49c7d931b668cb00004d20a40000088640142c04804c1809d22806d1f001740000368f800a160240268405e4efc6c4946580002670400004ce0d8000022170050b0120130202748a01b47400400004db020006d1d00142c04804cf8095549d62ca323000056ce8050002bc7842c120110a802000026c8141d695c0368d800a169006d1b00109da8453fa674028001522841d22806d1580041ff187c33676ae95829),
  (0x92391282e4973ff9f0591a5559890db1ce469,0x3a014000ad6c1ee3a43c5015b467800026c5ee6cce93c5013b82d98a0009dc121af496ff275e0a000ada33c0001322f7366749e2809d416cc50004ea0bbff2465668d10bc12013cce885e02402a96f9dde9a83a75907332fff9f7366749e2809bc16cc50004de0bbfda102667b9b041d693d7013682d7a162a4026d05f06b9075a4f5c04da0a16024026d040001122802748a01b52c006800036a5800a160240273406447ea4f7360749e2809ac16bc50004d60be0d71d278a026b0400004d60a160900890c0100001362000026b405075a5700da9200285a401b52400400004e58084096d4f736083ad27ae026905af42c54804d20be0d720eb49eb809a4142c04804d2080002241004e914036a38008000099100036a3800a1602402724046763d44c8f736683ad27ae026705b342c54804ce0d1de18ecc333a46485f82402b5be4b23817a9f736683ad27ae026305b342c54804c60e92b83f32a6107b9b041d693d7013082d7a162a4026105f06b9075a4f5c04c20a16024026104e9140369f8008001b4fc0050b01201382027274050002896c1ee3a478a028949c00009f17b9b341d693d7013f0b66858a9009f85bed95d014000a56c1ee3a478a02940000295f06b8e91e280a59c00009d17b9b341d693d7013d0b66858a9009e868f6cb35e140014ce4e00004d8bdcd9a0eb49eb809d85b342c54804ec3e1996b5e0a000adadc96e89),
  (0xbc290a4210bc210bc1e0a8310a4260a5d29a637a,0x911e55758933f04504a36918181af014de0b43a49117f620cb14de0b00849d17f6097734cb8df06963441e474951303c44ddc64494e7054530bd4223d91929ce0b5a68cb00004c4220f7360749e2809f416bc50004fa0be0d71d278a027d07a042c120112a802fc020eb4ae01b56c0050b48036ad800dd00b01559824a3242f04804f8a16024027c5ee6c1075a4f5c04f60b5e858a9009ec17c1ae41d693d7013d8285809009ec1000044a600a16024026f404e914036ac8008001b5640050b012013b602829e18f9194658000274400004e8bdcd81d278a027905af140013c82f835c749e2809e41000013c828582402251006000013760283ad2b806d5700142d200daae0020000276404275d969ca9),
  (0x5c7e75552994a156a4ca1471aaf87,0x7d7fa232d54d40a7674b27000026c5ddd02e44a89a700002645e5489e7326fe830642985fe84d0cacefe9c7b531a946924a2acbce03656b805236a98535fa41d0290487e92d8a4ce8140009a854239a930e99400099878478751aa1174ca0004c4300000528bdc98c09),
  (0x683d368e1e32b05a29512e302e484d4e8,0x9233c00013633100013d83176aa0400052a22ad1ec0000277052e95d00a00056d19e00009a66200027505e9346aaed761308482c0e124a4000027c400004dc2e8140009b8400004d2083c4e3c94e8050002a94201e17427336492981029800004c42f72494aa6f4993557dabcf33a49252a955324d56605d1cc43a05000264465c5a53200013cc7d450c68ca9900009a5efd8fdbc29),
  (0x158ba091e9e14ca62e158cdf6eb172d4d2a89,0x51c397e7a5297de16e511e60000459600800009b84e914036e8800e0001b7440050b0120135300c047af5a4a0000459200800009a84e914036e7800800005120006dcf00142c04804d44022fcb96ed985824022c700400002950b01201330a0eb4ae01b7340050b48036e6800800009a780426ed2596e9b0000116280206bea4c65410000a269f9b69e0daa4d116f35543999228f8aca48d708551cd7e60000457600800009e4e914036e08008001b7040050b0120134300a08f4c049457200800009a4e914036df800c0006dbf00142c04804d04022fcb843d91e9b690beda68cb00004c422008000008b7e004e914036b340030803921119e00009f19880009fc1746a500000a65d014000a58cf00004e8cc40004fa0d23),
  (0x148a4521e123ca222514bab05df8369520369,0x48b4b05452245a34ac29522d1a4754ce64ccb4e7ad51813000022e500400004e209d22806deb00100036f5800a16024026da014156542c1201171803216024026f05075a5700dbd200285a401b7a400400004dac0213b6b67ea335d12eb00471d1980001179c00a40748a01b5ea00142c04804d208001b5ea001120069ccd28c98000289474050002821100810b048045b600a16024026705075a5700dbc200285a401b78400400004d8c02b05399a8c90b60900a542c0240295d042c524029c50b00900a7142c024029e1000045b2008000099413a4500dbbe0020006ddf00142c04804d8402819cd9013000022d700400004c609d22806ddd001400036ee800a16024026be01909fa56c9740500028c4000028c40000296142c120116a802000014a8580900984141d695c036ed800a169006ddb0010000135d0083f6f7696643a4500dbb200285809009ad804239643cca95b6706aa2b29),
  (0x7837a8fa3a7d644701915ae3b20228a452299,0x230f00400004db02748a01b854004000dc2a00285809009cb80503434272600004617002c80748a01b64a00142c04804d9020006d928005c801c91d014000a3160e042c120118580285809009ae05075a5700dc2200285a401b84400400004e4c02b0d0b00900a57410b14900a1142c024028450b00900a1410000461200800009aa04e914037078008001b83c0050b0120139100a071967410b14900a650b00900a6400011838020000269813a4500dc1a0020006e0d00142c04804e3c0281a15740500028900000a250b0480460a00c85809009a205075a5700dc1600285a401b82c00400004e340213c9765a915864d800008c04010000133409d22806e07001900003703800a16024027120180b1aa898000117f8020000265813a4500dc0a002000014708001b8140050b01201387008cee7de8216292014a85824022fd004000028a142c04804c90283ad2b806e0300142d200dc060020000270a010a3ced1321609008bec013042c04804c70283ad2b806e0100142d200dc02002000027060106933a8000117c8020000262813a4500dbfe002000014108001b7fc0050b012013810084e97b4993086289a77df392caaef474a0a548cdc78752a45af5dc29),
  (0xc87a23a8cc5fa0e712391e9540891b4a6539,0x41092694e49e09a32c00013f0f81e00000231a801dc03a4500db430008001b686001ae010223f17fb2519600009e8400004f4200002668100004633002000027a813a4500db41000a16024027a8100036d0400200002754046b00641aa7946460000ad9d00a000568d12085824023270050b012013cc0a0eb4ae01b8b40050b4803716800800009d7805610f4175cd7888f410b0a480558a1600900ab10000464a00800009e204e91403715800c0006e2b00142c04804eb403216655026ad586633a085852402a450b004805489d22806e2900142c04804eac0211103757ca309d47a014000aa648a2fd45e5cdc22ce315fe5efb1ca02e42462bfcbddb97e903dc8c6460000ad8000118d8020000273813a4500dc4200380006e2100142c04804e8c03016654d3f0a5ea6321609008c6401442c04804e50283ad2b806e1f00142d200dc3e002000027420108881c5e4ae216a318b8020000271813a4500dc3a0030001b8740050b0120139f00828bf49a9600ae538c8000027906071102e5be7506d46770528bf1623c08133b8cea0a517e2b8319173a71),
  (0x2e164131504a8b4236423621561e19498,0x19ae57a0762988505a323000056c88f98b3d100d05415da71000013cf00cc527ad908000013cd00c432aa9400002998c98000299000013cb00d032ac00002792010fa83519f802275fe84c0000278a010cad7519d8022748124d8c3db1aa00000a2400002845d2ded360c64264869b5b3140013cb25829489),
  (0x2926704b6d4a1fa9502f7e782926362b8,0xd6933a6b5324d3095597b9b33a4f1404c1032958d47a594ce80a00053439a04b0a9d414000a58681000144a22837ef50500029218aa20c9310cda7ea8c8c000154a00002361004e914037338009ad92693b3140013a83628bc6732a6ac568608a6c8c9800028c58000046b6009215da128d180002846a400005133cfcce7099d3d45a22f4d6a6fc2f654b277ed0d9d74ca8908a7c32),
  (0xd4c41ae805ba08fc23378d4b04a158a4a86e9,0x28c98000284487b9b03a478a028705af0a000a1c17c1ae3a478a028704e000004699002748a01b74e00100036e9c00200002676011dd00a00056b60f71d21e280ada3460000a65ee6d0e91e280a1416d0280028505b390baf0500056d1a30000512f7368748f1405060b68140014183346ab75e140014082d78a0009be0609596fb267b9b03a478a02996bc28002997c1ae3a478a0299c69254f7368748f140512da0500051288a7b7bee6d0e91e280a56d028002962e6cc64d9c25749a9d00a00056d2000028997a90d493462e11b40709990e9140374080097e0b612a20000528f3fecf7a6670b31a2899502cc68a266c6bc280028c64d0d0424a00000a25af0a000a11712ac4f19),
  (0xada75bd8f81ab89024108a5b9119907894249,0x464c0001448000051285824023af00642c024028105075a5700dd6a00285a401bad400400004c6e0084f37dfa35c83ad23d701430d10b08900a1847e92d5c4c00008eac01d03a4500dd6200380006eb100142c04804c6600c864153e0d71d23c5014e2000014e285824023a9004000028942c0240296141d695c03757800a169006eaf0010000131880213c5363a7004000029213a4500dd5a002000014a0006ead00142c04804c5e00d01f65ed8748a01baac004000dd56002858090098b4010a1df55100002896fa405593a20c1d5334595ed923e8f1e940cc00008e6c01a0e91403750800e0001ba840050b0120131180331715400008e640100000a313a4500dd3e00200001448001ba7c0050b0120131080233bd761609008e5c0100000a542c02402845075a5700dd3a00285a401ba7400400004c3e0085263f099b0c7bea0000472600858068c9519c35d19),
  (0x7c93c6a351a8d46a33179286c301761bd9529,0x1000023cf004100e9140376a800880001bb540050b0120132b8022f7819cbd2930862893a13017f85f2ea431cb9ab31171a0916ebfe88b8c7a78c664845463c542b4e222a31e29b5edd115e9f349eaa373643a2f8d80ca00000a25ef764ddf29a5197e67894ae645bdde561d4a957bbcac3a9923260000a3161f06b8e91e280a586c10b0480476a00a1601201438283ad2b806ebb00142d200dd760020000263d00561a16012014b19216c12014228580480508be0d720eb48f5c052428580480524200008ecc0100000a1413a4500dd720020006eb900142c04804c7600a071967c1ae41d691eb80a3850b00900a38400011d8802301d22806eb7001000375b800a16024026390050366a),
  (0x8b0dc3c1e0f0783c1e77c80721e0f0783c1e9,0x400008fbc0100000a4204e9140377a8008000052208001bbd40050b0120133b802142b2610c5134cb4f557274494c0aeb252a5d4094a8e6824aa312892a8c492610000047be00a201d22806ee5001080000ddca0028580900999c0190715538c00008f740100000a1e04e914037718008000053c20006ee300142c04804cca00838ac984316136d29f5d8754c96c438b25acc2a494b272a252c9a909),
  (0x125c6cc23a74b22e6e5c0ac671f9344aa4e79,0x45051be4cce821629201450a16012014ca160120145080002206801fc03a4500de260020006f1300142c04804d2a00a05959eba0280014308000050c2858240220580190b00900a7a05075a5700de2200285a401bc4400400004d2600832b3d8e53ee1133a0280014e3c2160900880e00710b00900a7205075a5700de1a00285a401bc3400400004d1e008191bd40000880a004000029b813a4500de1600200001448001bc2c0050b012013468032080530facc403002000014d409d22806f0900100000a50003784800a160240268b00427b03e332991b07b8e91e280a11220874b944ba0280014ad73e0748f140532e80a000532e4aafb2bb0a6731f3416592f5e469bac4b988b042c12011fc803b0216012014ac0a0eb4ae01bbfc0050b480377f800800009a04010d2000023f70040000294813a4500ddfa002000014c820006efd00142c04804cfe00c027a56c7ea008000052702748a01bbec004000029704000ddf6002858090099f4010a528c93d042c524029400011f98020000149409d22806ef900100000a541000377c800a160240267b004294a0e4c00008fc4018c03a4500ddee003300001bbdc0050b0120133c8030142a),
  (0x351f26af693be8a04b230ec3d6bf5df65a2b9,0x740280015ae8050002a97337bdbae7c0e90f14056ba014000ad7b3241b46460000aa50000110ac008000050e809d22806f3100120000de6200285809009acc01809332d88520040000286c04e91403797800e0001bcbc0050b012013588022f27962642c1201109c00a216012014320283ad2b806f2d00142d200de5a002000026af0040ffa764c4250020000142e02748a01bcac0060003795800a16024026ad00409047873326366280027e4060ec6b1b3140013ee02f552f766280027d4074227d80000289948175a1e7fb24c943a02800140826010216090088320050b00900a0b0141d695c0378f800a169006f1f00100001350802b05331a858048052a1601201462e8216292014f0a1601201410a16012014f08000220b80100000a09013a4500de3a0020006f1d00142c04804d3e00a05f74f41333a0858a48053428580480538a16012014d08000220a8010e00e9140378d8008001bc6c0050b0120134e802817409892858240220980190b00900a050141d695c0378c800a169006f190010000134d80213dcef6ab4cfb00d5d4d9),
  (0x389a91e29bfe071d90990703c2396c26505c9,0x247b9b33a4f1404c9402f73e7fd13ee6cce93c50132300e611dc5accf7368748f140512da050005132eaaa81d5916cf489014d193000051e0bc0e80a00050980930000008ea2005c803a4500dc5f000a1601201472020006e2f800400004fcc0227eaa32300005528e8050002b61e2c10b04804445002858048051b80a0eb4ae01bd2c0050b48037a5800800009b3401581faf410b0a480564285802402b450b00480564200008886004000028d404e914037a48008001bd240050b01201365802817cf5bd042c29201570a1600900ab142c012015708000222080100000a33013a4500de8e0030001bd1c0050b012013648032150efb3a085852402aa142c0120152285802402aa13a4500de8a0020006f4500142c04804d8e008482c91a636a5981892e8b2f06268c8c00015a0000886e004000028a404e9140379e800e0001bcf40050b0120135f8033131efb0000221a80100000a27013a4500de7600280006f3b00142c04804d7a008ac716c9858240221980190b00900a250141d695c0379c800a169006f390010000135d8020ab7b359991b07b8e90f140573902715),
  (0x53d18524ab4a5d572e44745de805f94910d4813ea,0x8e9140356e8009d22806f750013a4500dc87000a0eb4ae01bdd4004000d3d48002748a01ba270005af010001ab6c004000dee60020006e428004000d3d3800285a401bdcc004000dd1280023811d22806ad90013a4500dee2002748a01b90600141d695c037b88008001a7a50004e91403744600096086900373000e9140356b8008001ab5c0043980042610000223380100004771002748a01ab540050b048044670020006ad500100004438800a4a289ee6c0e93c50133b00b5e28002676017c1ae3a4f1404cec0276000000886f00142c04804dda0084400748a01ba1d0005da000003743a00086adda519300005128f7360748f1405342d7850005342f835c748f1405343a000008eda006a803a4500dc7b0008001b8f600100001307802816b01d128c980002940000295ee6c0e91e280a585af0a000a585f06b8e91e280a584000029610000476b002000014a602748a01b8f200142c0240294c04000dc7900080000983401a0b580e899ee6c0e91e280a485af0a000a485f06b8e91e280a4864000011da400d100748a01b8ee00142c0240294404000dc7700080000982c0118f920ed948f736074878a02b96bc140015cbe0d71d21e280ae710b0480445d002858048052780a0eb4ae01bd8c0050b48037b1800800009b9401584cb09d99d3ee6c1075a43d70154b5e8582a402a97c1ae41d690f5c055285802402a90000445b0020000149a02748a01bd84004000dec200285809009b8c0140ce21d4546f9f736083ad21eb80ad6bd0b0548056be0d720eb487ae02b50b00480568000222c80100000a4b013a4500debe0020006f5f00142c04804dc200a066f9066e77cc8000088ae0040000292404e914037ae800900006f5d00142c04804dbe00bc66f901be7dcc4550020000148e02748a01bd6c0070000deb600285809009b7401187b7ed6a81c46000044530020000148a02748a01bd640050000deb200285809009b6c011870ddd793004616090088a200642c0240290c05075a5700deae00285a401bd5c00400004db200832e85209d90231),
  (0x2b282e2d43425e648c8,0x1109c58c000243e4c6000244d1313c000913c4c93000489a278178000f000a47d000313c4c60025200a91ec000a2ea0002c008e928060f8e00047c70000e0096f800eee003224000f56000d1480010700)]

private def bases : Array ℕ := #[
  0x400010000800008008004000200c4421404840116a2,
  0x8008000800010008004000200c0021404840116a2,
  0x20000000000004001000400220044021404840116a2,
  0x20008001800400220044021404840116a2,
  0xb00600200040421404840116a2,
  0x80008000300200200040421404840116a2,
  0x1000000808001200200200040421404840116a2,
  0x40008000200200200040421404840116a2,
  0x8000900200200040021404840116a2,
  0x20001000004008000900200200040121404840116a2,
  0x800004008000300200200040021404840116a2,
  0x20000800040008000100200200040131404840116a2,
  0x40000040040008000100200200040121404840116a2,
  0x200200000021404840116a2,
  0x80000000800400200220021884840116a2,
  0x100040008000100400200220021804840116a2,
  0x8000800400100400300220021004840116a2,
  0x8000000000100200200020121004840116a2,
  0x40008000100200200020121804840116a2,
  0x20001000000800400100200200020131004840116a2,
  0x1000040002001040200200020021804840116a2,
  0x20040008000040200200020021804840116a2,
  0x100040200200020021004840116a2,
  0x40001000006000100040200200020421004840116a2,
  0x10000020002008101040200200020021004840116a2,
  0x20002000100040200200020021004840116a2,
  0x10002000400100010040601884040116a2,
  0x10004001000200100040281884040116a2,
  0x20000800010002000400200100040281984040116a2,
  0x1000008008001020100100040201884040116a2,
  0x8008001020100100040201884040116a2,
  0x200040008000020100104040201884040116a2,
  0x40008000020100100040201884040116a2,
  0x400010004000a000020500100040201884040116a2,
  0x10000400010004000a000020100100040201884040116a2,
  0x4000200080000040281084060116a2,
  0x40004000200010200040601084060116a2,
  0x4000000010000800200010200140201084060116a2,
  0x80002000801200010200040201084060116a2,
  0x4000080002000800200010200040201084060116a2,
  0x20000000020008000400500220040281184040116a2,
  0x20001000010001000400500020040281184040116a2,
  0x1000000004001000100220044281184040116a2,
  0x80010004001400100020040281184040116a2,
  0x1000800100020140281084040116a2,
  0x20000800040008000100100020040281084040116a2,
  0x2000080004000c000100100020040281084040116a2,
  0x4001800100020040601084040916a2,
  0x400080004001800100020040601084040916a2,
  0x400008000800040004001000100020040601084040916a2,
  0x40002081000104020040601084040116a2,
  0x50000800020000081000100020040601184040116a2,
  0x40000001020000081000100020040601084040116a2,
  0x4000020140020040221084040116a2,
  0x20020004000020100020040221084040116a2,
  0x200010002000200100020144201084040916a2,
  0x8000280010002000200100020140201084040916a2,
  0x80000400200100020040201084040916a2,
  0x2000800080000400200300220040201084040916a2,
  0x80000080200100220040201184040116a2,
  0x80080002080200100020040201184040116a2,
  0x1000080080002080200100020040201184040116a2,
  0x800080000080200300220040201184040116a2,
  0x2000800088000080200100220040201184040116a2,
  0x800080000080200100020040201184040116a2,
  0x20000100010000080200104020140201084040116a2,
  0x100080200100020140201084040116a2,
  0x1000000000100000100080200100020140201084040116a2,
  0x1000042000080200100020040201084040116a2,
  0x10001000042000080200100020040201084040116a2,
  0x20001000002000080200100020040201084040116a2,
  0x400020001000002000080200100020040201084040116a2,
  0x100020004201004060116a2,
  0x20010002000400200020004201004060116a2,
  0x80010002000a000c301404040116a2,
  0x2000100000200800100020002000c301404040116a2,
  0x100020004000100200220004301404040116a2,
  0x1000010000020400200120004301404040116a2,
  0x2000040010000020400200020004301404040116a2,
  0x1000008008001100010020004701004040116a2,
  0x10000200020008000900010020004701004040116a2,
  0x4000000004000800010001002000c701004040116a2,
  0x1000040000001040008000100010020004701004040116a2,
  0x200040001000100a0204301004040116a2,
  0x10000800009001000100a0004301004040116a2,
  0x10000000800088001000100a0004301004040116a2,
  0x400000008000800008001000100a0004301004040116a2,
  0x48000400100010020204301004040116a2,
  0x1000008000400100010020204301004040116a2,
  0x2000100000800040010001012000c301004040116a2,
  0x80008000400108010120004301004040116a2,
  0x20080008000400900010120004301004040116a2,
  0x100004000008000400040010001002000c301004040116a2,
  0x800001000080044000400100010020004301004040116a2,
  0x100000024004301004040116a2,
  0x40000000800100200024044201404040116a2,
  0x8000800000802002000a4044201004040116a2,
  0x800100200024044201004040116a2,
  0x20001000000000000008400120044201004040116a2,
  0x20000200040001000108500120044201004040116a2,
  0x4000400040001000008400120044201004040116a2,
  0x400040001000008400120044201004040116a2,
  0x1000000000021000500220044201404040116a2,
  0x1000000400021000500220044201004040116a2,
  0x40004004001100400220144201004040916a2,
  0x20004004001100400220044201004040916a2,
  0x40002004001000400220044201404040116a2,
  0x40000000000404001000400220044201104040116a2,
  0x800004000400a0040002004c201404040116a2,
  0x80000400040080040002004c201404040116a2,
  0x80008000008080048002004c201004040116a2,
  0x80008200008080040002004c201004040116a2,
  0x40080008400800400020144201004040916a2,
  0x800800080000400800400020144201004040916a2,
  0x800080000400800400020144201004040116a2,
  0x20001000080001010800400020044201004040116a2,
  0x800800080001000800480020044601004040916a2,
  0x800080001000800400020044201104040116a2,
  0x20800080001000800400020044201004040116a2,
  0x800080001001000220024004201004040116a2,
  0x8004001000020024004201004040116a2,
  0x1000880080008001100420120004201004040916a2,
  0x800000000001000420120004601004040116a2,
  0x4000a000a0120004601004040116a2,
  0x4000800020120004601004040116a2,
  0x1000080020004000800020120004601004040116a2,
  0x80008000a00020120004201004040116a2,
  0x100008000c000a00020120004201004040116a2,
  0x200080008400a00020120004201004040116a2,
  0x400800080008000a00020120004201004040916a2,
  0x800080008000a0002012000c201004040116a2,
  0x20800080008000a00020120004201004040116a2,
  0x4000000004000c000200420120004201004040116a2,
  0x40000000040008000200420120004201004040116a2,
  0x400020001000010008001200020120004201004040116a2,
  0x40001000c000200220120004201004040116a2,
  0x4000400010008000200020120004201004040116a2,
  0x800020020002001000020220104201004040116a2,
  0x1000040000080020002001000020220004201004040116a2,
  0x800040004000a00420020004201004040116a2,
  0x40010000c00040004000800420020004201004040116a2,
  0x80004000400080042002000c201004040116a2,
  0x200010004000800020020004201004040116a2,
  0x400100100300a04440906a2,
  0x80002000080080120100110204440906a2,
  0x40002000080480020100110204440906a2,
  0x40000000010002000280080020100110204440906a2,
  0x8000400010002000080080020100110204440906a2,
  0x800040000200004080120100100204440906a2,
  0x800008004000400180020100100204440906a2,
  0x1000040030001000200080020100100204440906a2,
  0x800080001000800400080220030a04450106a2,
  0x1000040000000080000a00800400080020020a04450106a2,
  0x800080000800800400080220020a04450106a2,
  0x800080000800800400080020020a04450106a2,
  0x20000800040008800200080080060020204450106a2,
  0x40000040040008000200080080060020204450106a2,
  0x4000100010008000404020080020420204450106a2,
  0x100040008000400020080020420204450106a2,
  0x100002000100040008000400020080020420204450106a2,
  0x80004000100022080020020204450106a2,
  0x1000800080004000100022080020020204450106a2,
  0x400000400200040001000200800a0020204450106a2,
  0x40000080020004000100020080220020204450106a2,
  0x20001000080020004000100020080020020204450106a2,
  0x800010101000200800a0120204440106a2,
  0x8008000800010001000200800a0120204440106a2,
  0x200080001001100020080024120204440106a2,
  0x4000010008001000100020080020130204440106a2,
  0x4000200008001000100020080020320204440106a2,
  0x4000040008001000100060080020120204440106a2,
  0x4000040008001001100020080020120204440106a2,
  0x100004000040008001000100020080020120204440106a2,
  0x8000400040008000c0060020020a04440106a2,
  0x1000040020004000800080060024030a04440106a2,
  0x40000080820004000800080060020020a04440106a2,
  0x40000000820004000800080060020020a04440106a2,
  0x20006000800080020020020a04c40106a2,
  0x40000010020006000800080020020020a04440106a2,
  0x200010004000800080020220020a04c40106a2,
  0x200010004000800080020220030a04c40106a2,
  0x800200010004000800080020020020a04c40106a2,
  0x10004000800080020020020a04440106a2,
  0x800028000400040080020220030204440106a2,
  0x20000080004000400040080020020030204440106a2,
  0x8000400040080020020220204440106a2,
  0x1000040000080024000400040080020220020204440106a2,
  0x20000080024000400040080020220020204c40106a2,
  0x40000800080005000400040080022020020204440106a2,
  0x40080020020020204440106a2,
  0x2000100400420180084208204040906a2,
  0x800100400400180084208204040906a2,
  0x800004008004001000c4208204040906a2,
  0x20000801000800400100084208204040906a2,
  0x20008000800600200180208204040906a2,
  0x80000801000420200180208204040906a2,
  0x4001000400200180208204040906a2,
  0x8000804001000400200180208204040906a2,
  0x400008000804001000400200180208204040906a2,
  0x4001000400200180208204040906a2,
  0x20000000040008000100200200080218a04050906a2,
  0x40000040040008000100200200080208a04050906a2,
  0x1000050000800002000100100200200080218204050906a2,
  0x10000800002000100100200200080208204050906a2,
  0x300200200080308204040906a2,
  0x40008000100200200080308a04040906a2,
  0x40000400040200200080208a04040906a2,
  0x800040000401040200200080208a04040906a2,
  0x10000c00040000400040200200080218a04040906a2,
  0x8000020000800400040200200080218204040906a2,
  0x20000020040800401040200200080218204040906a2,
  0x20000800400040200200080218204040906a2,
  0x2000000000020000800400240200200080208204040906a2,
  0x800020000800400040200200080208204040906a2,
  0x20000000020008000400480240080118a04040906a2,
  0x20001000010001000400480040080118a04040906a2,
  0x1000000004001000080040084118a04040906a2,
  0x80010004001400080040080118a04040906a2,
  0x4001000080040080118a04040906a2,
  0x400000200400080010001200c0080118204040906a2,
  0x100010004001000020040180118284040906a2,
  0x40001000002004001000020040080118284040906a2,
  0x800020040010000200c0080118204040906a2,
  0x10000800120040010000200c0080118204040906a2,
  0x2000000000020002004001000020240084118204040906a2,
  0x2000020002004001400020040080118204040906a2,
  0x200002000a004001000020040080118204040906a2,
  0x2000000100400040000401000180060080018204040906a2,
  0x4000100400040000401000180040080018204040906a2,
  0x20000800040004001200100040080018204040906a2,
  0x100004000080005000c001000100040080018204040906a2,
  0x800040004001000100040080018204040906a2,
  0x8008001800180040080408204040906a2,
  0x4800a001000180040080408204040906a2,
  0x20000800040008001000180040080408204040906a2,
  0x1000000080002401000120040080408204040906a2,
  0x20008000800004010001200400c0408204040906a2,
  0x100800080000401000120040080408204040906a2,
  0x800040004001200100040080408a04050906a2,
  0x400080004001800100040080408a04050906a2,
  0x1000010004001000100040080408a04050906a2,
  0x1000100040010001000400c0408a04040906a2,
  0x1000010804001000100040080408a04040906a2,
  0x20001000000804001000100040084408a04040906a2,
  0x10000a084001000100040080408204040906a2,
  0x2000000101000002084001000100040080408204040906a2,
  0x1000012004001000100040080408204050906a2,
  0x20001000002004001000100040080408204050906a2,
  0x4020001000002004001000100060080408204040906a2,
  0x1000002002001240180040080008204040906a2,
  0x800000808001200180060080008204040906a2,
  0x1000000800080a001200180040080008204040906a2,
  0x400010000008000808001200180040080008204040906a2,
  0x20008100240180040080008204040906a2,
  0x20001000020008000240180040080008204040906a2,
  0x200004000a0008000200180040080008a04050906a2,
  0x400400020008000200180040080008204050906a2,
  0x400020008000200180040080008a04040906a2,
  0x2000400020008000200180060080008204040906a2,
  0x400020008000200180040080008204040906a2,
  0x200180040080008204040906a2,
  0x40004011200100040080008204040906a2,
  0x800010000000040006001200100040080008204040906a2,
  0x80002000400040002001000400c0008204040906a2,
  0x400080002000400060002001000400c0008204040906a2,
  0x8000200040004000200100040080008204040906a2,
  0x800008008004002000a0018204860106a2,
  0x10000400000000800009008004002000a0008204860106a2,
  0x8000800008008004002000a0408204860106a2,
  0x200008000800008008004002000a0008204860106a2,
  0x40000000040008000200200200020009a04860106a2,
  0x20040008000200200200020009204860106a2,
  0x4000100000008000104040200220008204860106a2,
  0x4000100040008000100040200220008204860106a2,
  0x2000100040008000100040200220008204860106a2,
  0x800080004000400042200020008204860106a2,
  0x400800080004000400042200020008204860106a2,
  0x40000000020004000400040200020408a04860106a2,
  0x1000040000020020004000400040200020408204860106a2,
  0x20000400020020004000400040200020008204860106a2,
  0x80000410400040200020208a04060106a2,
  0x800800080000400400040200020208a04060106a2,
  0x4000200080000400400040200020208284060106a2,
  0x4000008002000400400040200020218204060106a2,
  0x4000200002000400400040200020308204060106a2,
  0x10040002000400400060200020208204060106a2,
  0x4000040002000401400040220020208204060106a2,
  0x4000040002000400400040200020208204060106a2,
  0x400040008002000600a0008204060106a2,
  0x8000200200040008002000600a0018204060106a2,
  0x400000208200040008002000600a0008204060106a2,
  0x200040008002000600a0008204060106a2,
  0x8000200200060008002000400a0008204070106a2,
  0x400000080200060008002000400a0018204060106a2,
  0x2000100040008002000400a0408a04070106a2,
  0x2000100040008002000400a0008204070106a2,
  0x2000100040008002000400a0008204060106a2,
  0x200040020008204060106a2,
  0x800024001000080200040020408a04060106a2,
  0x20001000004001000080200040020408a04060106a2,
  0x4001000080200040020008a04060106a2,
  0x1000000000040022001000080200040020408204060106a2,
  0x20020400040022001000080200040020008204070106a2,
  0x20000400048002001000080200042020008204060106a2,
  0x8001400180046020408a04050106a2,
  0x20001000010008001400180004020408a04050106a2,
  0x40008001000180046020408a04050106a2,
  0x1000040000100040008001000180204020408a04050106a2,
  0x42000100040008001000180004020408a04050106a2,
  0x1000000004001000100046020408a04050106a2,
  0x1000000001000010004001000100006020408a04050106a2,
  0x20001000010004001000100204020408a04050106a2,
  0x1100018004001000100004020408a04050106a2,
  0x100010008001400180004020008a04050106a2,
  0x20001000004008001400180004020008a04050106a2,
  0x40008001000180004020008a04050106a2,
  0x40001040040008001000180004020008a04050106a2,
  0x1000010004001000080004020218a04050106a2,
  0x40001000014004001000080004020018a04050106a2,
  0x20001000004004001000080004220008a04050106a2,
  0x40004004001000080004020008a04050106a2,
  0x40004004001000080004020008a04050106a2,
  0x20000000000008001000022084020408204050106a2,
  0x40008001000020084020408204050106a2,
  0x800040004001000020084020408204050106a2,
  0x4000800100022084020008204050106a2,
  0x80004000100120084020008204050106a2,
  0x400001004000100220084020008204050106a2,
  0x200400020004000100020084020008204050106a2,
  0x4000100020084020008204050106a2,
  0x4000000100018000402040820c050106a2,
  0x200010000100040010000802040a040820c050106a2,
  0x800400100008020402041820c050106a2,
  0x4000000080004020408204050106a2,
  0x10000400040004000040180004020408204050106a2,
  0x400040004000040280004020408204050106a2,
  0x200400040004000040280004020408204050106a2,
  0x1000200040000c4080004020408204050106a2,
  0x2000400020004000440080004020408204050106a2,
  0x8000400020004000040080006020408204050106a2,
  0x80008000400020004000040080204020418204050106a2,
  0x80008000400020004000040080004020408204050106a2,
  0x80008000100010008020602000820c050106a2,
  0x100000000000008000200010008020402000820c050106a2,
  0x20000000008000800020001000802040a000820c050106a2,
  0x400008001000200050008000402000820c050106a2,
  0x100008001000200010008000402000820c050106a2,
  0x40001000084000900100080006020008204050106a2,
  0x800080000100100080046020008204050106a2,
  0x10000100100082004020008204050106a2,
  0x4000100001001000c2204020008204050106a2,
  0x4000400010000100100180204020008204050106a2,
  0x8000200010000101100080204020008204050106a2,
  0x8000200010000100100080204020008204050106a2,
  0x8000100010000100100082004020008204050106a2,
  0x200000000100010000100100180004020008204050106a2,
  0x8000100010000101100280004020008204050106a2,
  0x100008000100010000100100280004020008204050106a2,
  0x200004000100010000101100080004020008204050106a2,
  0x80008001000180004020408a0c040106a2,
  0x80000011000500004020408a0c040106a2,
  0x10000080040010001000040a0408a0c040106a2,
  0x1000008004001000100204020408a0c840106a2,
  0x8004001000100004020408a0c840106a2,
  0x1000001000010008004001000100006020408a0c040106a2,
  0x1000010008004001000100004020408a0c040106a2,
  0x1000080002800400040004120018a0c040106a2,
  0x4000800080000800400040004120018a0c040106a2,
  0x800400040004120008a0c040106a2,
  0x40000000804000800400040004120008a0c040106a2,
  0x400080001001080280004020008a0c040106a2,
  0x8001000280004020008a0c040106a2,
  0x400400080010002800040a0008a0c040106a2,
  0x80040008001000280004020008a0c040106a2,
  0x2000080040008001000280004020008a0c040106a2,
  0x80080010001800040a0008a0c040106a2,
  0x8000080008008001000180004020008a0c040106a2,
  0x40040010000802040a0008a0c040106a2,
  0x200200010000080040010000800040a0008a0c040106a2,
  0x20000040008004001000080204020008a0c040106a2,
  0x2000000800080008004001000080004020008a0c040106a2,
  0x800080008004001000080004020008a0c040106a2,
  0x80000000001000080004020008a0c040106a2,
  0x400000100400080002000c2004020108a04040106a2,
  0x4000001400082004020108a04040106a2,
  0x800040008001000082004020108a04040106a2,
  0x40008001000082004020108a04040106a2,
  0x80002001000280006020118a04040106a2,
  0x80002001000280044020118a04040106a2,
  0x800080002001100280044020118a04040106a2,
  0x1000040000400010002001100280004020118a04040106a2,
  0x400010002001000280004020118a04040106a2,
  0x20001000080000901000280004020108a04040106a2,
  0x80002801000280004020108a04040106a2,
  0x8000800080000801000280004020108a04840106a2,
  0x80008000800008010002800060a0108a04040106a2,
  0x2000000010800080000801000280004020108a04040106a2,
  0x40010000800460a0118a04040106a2,
  0x80001004001000080046020118a04040106a2,
  0x20001000010004001000080006020118a04040106a2,
  0x20001000010004001000080204020118a04040106a2,
  0x100018004001000080004020118a04040106a2,
  0x40000100050004001000080004020118a04040106a2,
  0x100008004001000080044020308a04040106a2,
  0x40000010008004001000080004020308a04040106a2,
  0x1000040001000004804001000080004020108a04040106a2,
  0x1000014004001000080004020108a04840106a2,
  0x11000014004001000080004020108a04040106a2,
  0x200010000040040014000800040a0108a04840106a2,
  0x20001000004004001000080004020108a04840106a2,
  0x20001000004004001000080006020108a04040106a2,
  0x80004020108a04040106a2,
  0x800100022004220008a04040106a2,
  0x1000080000800100022104020008a04040106a2,
  0x80000800100022104020008a04040106a2,
  0x40000400004000800100062004020008a04040106a2,
  0x8000200004000800500022004020008a04040106a2,
  0x40004000300120004020008a04840106a2,
  0x40004000300120004020008a04040106a2,
  0x40000000840004000300120004020008a04040106a2,
  0x1000040000040040004000500120004020008a04040106a2,
  0x200400040004000100120004020008a04840106a2,
  0x2000001010400040004000100120004020008a04040106a2,
  0x40004000100020004020008a04040106a2,
  0x1000040000040040004000500220004020018a04040106a2,
  0x40000040040004000500220004020008a04040106a2,
  0x4000004004000c000100220004020008a04040106a2,
  0x400040004000100220044020218a04040106a2,
  0x2000000800400040004000100220004020018a04040106a2,
  0x2000000000400060004000100020004020218a04040106a2,
  0x2000000800400060004000100020004020018a04040106a2,
  0x400060004000100020004020008a04040106a2,
  0x8000200040004000100020004020008a04040106a2,
  0x80000200040080046120108204040106a2,
  0x8000000080000200040080046120108204040106a2,
  0x800080002000040080006120108204040106a2,
  0x2000040080006120108204040106a2,
  0x20002000040080044120108204040106a2,
  0x400010000200020002000040080044120108204040106a2,
  0x200010002000044080004120108204040106a2,
  0x4000400010002000044080004120108204040106a2,
  0x400004000100020000c0080004120108204040106a2,
  0x8000400010002200040080004120108204040106a2,
  0x8008000400010002200040080004120108204040106a2,
  0x400008008000400010002000040080004120108204040106a2,
  0x80000800100080026020108204040106a2,
  0x8000800080000800100080026020108204040106a2,
  0x800080000000100080026020108204040106a2,
  0x10008001000100080064020108204040106a2,
  0x40000000000007000100080024020108204040106a2,
  0x80003000100080024020108204040106a2,
  0x40000000080003000100080024020108204040106a2,
  0x40000000880006000100080024020108204040106a2,
  0x800080002000100080024020108204840106a2,
  0x2000000010800080002000100080024020108204040106a2,
  0x200000000800001001000800460a0108204040106a2,
  0x10008000800001001000800460a0118204040106a2,
  0x1000000001000011000100100080046020108204040106a2,
  0x1001000041000100100080046020108204040106a2,
  0x40020001000001001100100080046020108204040106a2,
  0x1000001000100100080046020108204040106a2,
  0x1000018000100100080006020108204040106a2,
  0x400020001000010000100100080006020108204040106a2,
  0x800010000110100080204020108204040106a2,
  0x1000040000800010000900100080204020108204040106a2,
  0x800010000300100080204020108204040106a2,
  0x800010000800030000100100080204020118204040106a2,
  0x800010000800010000100100080204020118204040106a2,
  0x10000800010000101100180204020108204040106a2,
  0x10000800010000100100080204020108204040106a2,
  0x100010000110100080004020108204040106a2,
  0x2000010000100010000900100080004020108204040106a2,
  0x10000100010001100100080004020108204040106a2,
  0x10000100010001100100080004020108204040106a2,
  0x400010000100011000100100080004020108204840106a2,
  0x400010000100010000100100080004020118204040106a2,
  0x400010000100010000100100080004020108204040106a2,
  0x800010000110100080024260008204040106a2,
  0x10100080124060008204040106a2,
  0x200010000800010101000801240e0008204040106a2,
  0x800080000010100080124060008204040106a2,
  0x800000000800300082024060008204040106a2,
  0x1000008080800300080024060008204040106a2,
  0x20001000000080800300080024060008204040106a2,
  0x400001000040008001000800240e0008204040106a2,
  0x4000010004000800180080024060008204040106a2,
  0x200000200010004000800100080024060008204040106a2,
  0x4000800000080006060008204040106a2,
  0x20000000080002800040080006060009204040106a2,
  0x8000800020000400800060e0009204040106a2,
  0x800080002000040080006060009204040106a2,
  0x80002800040080104060009204040106a2,
  0x40000040010002000040080004060019204040106a2,
  0x200000800040010002000040082004060009204040106a2,
  0x100008000000810002000240080004060009204040106a2,
  0x800000810002800040080004060009204040106a2,
  0x1000011000400040080046060008204040106a2,
  0x20020001000001000400040080046060008204040106a2,
  0x40001000014000400040080006060008204040106a2,
  0x1000040001000014000400040080006060008204040106a2,
  0x2000000201000011000400040080006060008204040106a2,
  0x200010000100004000400800060e0008204040106a2,
  0x40001000014000400040080104060008204040106a2,
  0x1000011000400040080104060008204040106a2,
  0x801000011000400040080104060008204040106a2,
  0x20001000010000400040080104260008204040106a2,
  0x20001000010000400040180104060008204040106a2,
  0x400010000100004004400800440e0008204040106a2,
  0x10000100004004400800440e0008204040106a2,
  0x1000040000010010000400440080044060008204040106a2,
  0x400010000401040080044060008204040106a2,
  0x20000800400010000401040080044060008204040106a2,
  0x1000000000400010000400240080044060008204040106a2,
  0x20008000400010000400040080044060008204040106a2,
  0x408000400010000400040080044060008204040106a2,
  0x100010000400044080004060018204040106a2,
  0x200110010000400440080004060018204040106a2,
  0x8008000100010000401040080004060018204040106a2,
  0x20000080001000100004000c0080004060018204040106a2,
  0x200008000100010000400040080004060018204040106a2,
  0x800100014000400040080004064008204040106a2,
  0x800100014000400040082004060008204040106a2,
  0x800100010000400040082004060008204040106a2,
  0x800100010000400044080004060008204040106a2,
  0x800100010000400044080004060008204040106a2,
  0x10100010000401240080004060008204040106a2,
  0x200000010100010000400440080004060008204040106a2,
  0x200000010100014000401040080004060008204040106a2,
  0x2000000101000100004000c0080004060008204040106a2,
  0x100010000400040080004060008204040106a2,
  0x400004000400240080026020008204040106a2,
  0x400440080064024008204040106a2,
  0x20001000008000400040080064024008204040106a2,
  0x10000080004000400800640a0008204040106a2,
  0x8000400440080064020008204040106a2,
  0x8000080008000400040080064020008204040106a2,
  0x80040000400044080124020208204040106a2,
  0x1000004000400044080124020008204040106a2,
  0x8001000008080400040080124020008204040106a2,
  0x20001000000080400040080124020008204040106a2,
  0x340004000400c0024020008204040106a2,
  0x40000200034000400040080024020008204040106a2,
  0x1000040001000014000400040080024020008204040106a2,
  0x40000040038000400040080024020008204040106a2,
  0x2000000801000018000400040180024020008204040106a2,
  0x801000030000400040080024020008204040106a2,
  0x20001000010000400040180024020008204040106a2,
  0x20001000010000400040180024020008204040106a2,
  0x8000020001001002200460a0018204040106a2,
  0x400000400060001001002200460a0008204040106a2,
  0x4800020001001000200460a0008204040106a2,
  0x10000000000800020001001000200460a0008204040106a2,
  0x10002000100100220046024008204040106a2,
  0x1000001000010002000100500020046020018204040106a2,
  0x40001000010002000100100020046020008204040106a2,
  0x2000040000140002000100100020006020008204040106a2,
  0x40000180002000100100020006020008204040106a2,
  0x1000040000100002000100100020006020008204040106a2,
  0x40000180002000100100020104020008204040106a2,
  0x40000180002000100100120104020008204040106a2,
  0x1000040000100002000100100120104020008204040106a2,
  0x1000040000100002000100100020104020008204040106a2,
  0x100002000100100020204220018204040106a2,
  0x100002000100100120204020018204040106a2,
  0x10100002000100100120204220008204040106a2,
  0x800100002000100100020204220008204040106a2,
  0x800100002000100300020204020008204840106a2,
  0x800100002080100300020204020008204040106a2,
  0x10100002000100300120204020008204040106a2,
  0x8000010140002000100300020204020008204040106a2,
  0x20000010100002000100300020204020008204040106a2,
  0x800140002000100100020204020008204040106a2,
  0x200008001000020001001000222040a0008204040106a2,
  0x20000800100002000100100020204020008204040106a2,
  0x2000110002000100100020004020018204840106a2,
  0x2000100002000100100120004220008204840106a2,
  0x2000140002000100100120004020008204840106a2,
  0x20002000100002000100100120004020008204840106a2,
  0x20002000100002000100100120004020008204840106a2,
  0x20002000100002000100100020004020008204840106a2,
  0x20001800020001001000600040a0018204040106a2,
  0x40002000180002000100100060004020018204040106a2,
  0x20001100020001001000200040a0018204040106a2,
  0x2000100002000100100022004220008204040106a2,
  0x20002000100002000100100022004220008204040106a2,
  0x20002000140002000100100022004020008204040106a2,
  0x402000100002000101100120004220008204040106a2,
  0x402000100002000100100020004220008204040106a2,
  0x402000100002000100300120004020008204040106a2,
  0x2000000402000140002000100180120004020008204040106a2,
  0x10000004020001000020001001001200040a0008204040106a2,
  0x2000100100020004020008204040106a2]

private def entry (i : ℕ) : SearchRow × List LocalWitness :=
  let k := i / 32
  let block := rowBlocks[i/16]?.getD (0,0)
  let bits := finiteRowWord block (i%16)
  decodeSubsetRow 21 i (bases[k]?.getD 0) bits

private def db (i : ℕ) : SearchRow := (entry i).1
private def witness (i j : ℕ) : LocalWitness := (entry i).2[j]?.getD (.ordinary .none)
private def guard (i j k : ℕ) (E : EdgeList) : Bool := localOK 4 k E (witness i j)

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
private theorem page124 : Segment 15872 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page125 : Segment 16000 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page126 : Segment 16128 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page127 : Segment 16256 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page128 : Segment 16384 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page129 : Segment 16512 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page130 : Segment 16640 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page131 : Segment 16768 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page132 : Segment 16896 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page133 : Segment 17024 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page134 : Segment 17152 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page135 : Segment 17280 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page136 : Segment 17408 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page137 : Segment 17536 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page138 : Segment 17664 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page139 : Segment 17792 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page140 : Segment 17920 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page141 : Segment 18048 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page142 : Segment 18176 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page143 : Segment 18304 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page144 : Segment 18432 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page145 : Segment 18560 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page146 : Segment 18688 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page147 : Segment 18816 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page148 : Segment 18832 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page149 : Segment 18848 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page150 : Segment 18864 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page151 : Segment 18880 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page152 : Segment 18896 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page153 : Segment 18912 16 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page154 : Segment 18928 9 := by
  decide +kernel

private theorem allRows (i : Fin 18937) : guardedRowValid db guard 21 i = true := by
  simpa using (append (append (append (append (append (append (append page0 page1) (append page2 page3)) (append (append page4 page5) (append page6 (append page7 page8)))) (append (append (append page9 page10) (append page11 (append page12 page13))) (append (append page14 page15) (append page16 (append page17 page18))))) (append (append (append (append page19 page20) (append page21 page22)) (append (append page23 page24) (append page25 (append page26 page27)))) (append (append (append page28 page29) (append page30 (append page31 page32))) (append (append page33 page34) (append page35 (append page36 page37)))))) (append (append (append (append (append page38 page39) (append page40 page41)) (append (append page42 page43) (append page44 (append page45 page46)))) (append (append (append page47 page48) (append page49 (append page50 page51))) (append (append page52 page53) (append page54 (append page55 page56))))) (append (append (append (append page57 page58) (append page59 (append page60 page61))) (append (append page62 page63) (append page64 (append page65 page66)))) (append (append (append page67 page68) (append page69 (append page70 page71))) (append (append page72 page73) (append page74 (append page75 page76))))))) (append (append (append (append (append (append page77 page78) (append page79 page80)) (append (append page81 page82) (append page83 (append page84 page85)))) (append (append (append page86 page87) (append page88 (append page89 page90))) (append (append page91 page92) (append page93 (append page94 page95))))) (append (append (append (append page96 page97) (append page98 (append page99 page100))) (append (append page101 page102) (append page103 (append page104 page105)))) (append (append (append page106 page107) (append page108 (append page109 page110))) (append (append page111 page112) (append page113 (append page114 page115)))))) (append (append (append (append (append page116 page117) (append page118 page119)) (append (append page120 page121) (append page122 (append page123 page124)))) (append (append (append page125 page126) (append page127 (append page128 page129))) (append (append page130 page131) (append page132 (append page133 page134))))) (append (append (append (append page135 page136) (append page137 (append page138 page139))) (append (append page140 page141) (append page142 (append page143 page144)))) (append (append (append page145 page146) (append page147 (append page148 page149))) (append (append page150 page151) (append page152 (append page153 page154)))))))) i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 4) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) : Dyadic G :=
  local_search_conclude (total := 18937) (root := 18936) G connected (by decide)
    distance cap floor ordinary atA atB near db witness [0,1,2,3,4]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.LocalDistance4

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near
  exact Erdos64BoundedCycles.LocalDistance4.complete G conn distance cap floor ordinary atA atB near
