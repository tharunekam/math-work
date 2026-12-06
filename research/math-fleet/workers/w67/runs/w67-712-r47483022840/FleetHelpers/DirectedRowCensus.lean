import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace FleetHelpers.DirectedRowCensus
variable {α : Type*} [DecidableEq α]

abbrev Domains (α : Type*) := α → List (Finset α)

def forks (s : Finset α) : ℕ := s.card.choose 2

def rowMax : List (Finset α) → ℕ
  | [] => 0
  | s::ss => max (forks s) (rowMax ss)

theorem fork_le_max {s : Finset α} {ss : List (Finset α)} (hs : s∈ss) :
    forks s ≤ rowMax ss := by
  induction ss with
  | nil => simp at hs
  | cons t ts ih =>
    rcases List.mem_cons.mp hs with h|h
    · subst s
      exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

def score (T : List α) (r : α → Finset α) := (T.map fun i=>forks (r i)).sum
def upper (T : List α) (D : Domains α) := (T.map fun i=>rowMax (D i)).sum

theorem score_le_upper (T : List α) (r : α → Finset α) (D : Domains α)
    (included : ∀ i ∈ T,r i ∈ D i) : score T r ≤ upper T D := by
  induction T with
  | nil => simp [score,upper]
  | cons i is ih =>
    simp only [score,upper,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (fork_le_max (included i (.head _)))
      (ih (fun j hj=>included j (.tail _ hj)))

/-- Exclude one destination at the specified source while retaining all other rows. -/
def exclude (D : Domains α) (i j k : α) : List (Finset α) :=
  if k=i then (D k).filter (fun s=>decide (j∉s)) else D k

private theorem exclude_keeps (D : Domains α) (r : α→Finset α) (T : List α)
    (included : ∀ k ∈ T,r k ∈ D k) (i j : α) (absent : j∉r i) :
    ∀ k ∈ T,r k ∈ exclude D i j k := by
  intro k hk
  by_cases h : k=i
  · subst k
    simp [exclude,included i hk,absent]
  · simpa [exclude,h] using included k hk

/-- The pivot may choose any directed pair, so a heuristic that selects a
conflict between locally maximal rows cannot affect completeness. Fuel bounds
pruning time. Exhausting fuel retains the search subtree. -/
def possible (pivot : List α → Domains α → Option (α×α)) :
    ℕ → List α → Domains α → ℕ → Bool
  | 0,T,D,need => decide (need≤upper T D)
  | fuel+1,T,D,need =>
    if need≤upper T D then
      match pivot T D with
      | none => true
      | some (i,j) => possible pivot fuel T (exclude D i j) need ||
          possible pivot fuel T (exclude D j i) need
    else false

theorem possible_complete (pivot : List α → Domains α → Option (α×α)) (fuel : ℕ)
    (T : List α) (D : Domains α) (need : ℕ) (r : α→Finset α)
    (included : ∀ i∈T,r i∈D i) (asym : ∀ i j,j∈r i → i∉r j)
    (enough : need≤score T r) : possible pivot fuel T D need = true := by
  induction fuel generalizing D with
  | zero => simp [possible,enough.trans (score_le_upper T r D included)]
  | succ k ih =>
    have bound := enough.trans (score_le_upper T r D included)
    simp only [possible,if_pos bound]
    cases hp : pivot T D with
    | none => rfl
    | some pair =>
      obtain ⟨i,j⟩ := pair
      by_cases he : j∈r i
      · have keep := exclude_keeps D r T included j i (asym i j he)
        have good := ih (exclude D j i) keep
        simp [good]
      · have keep := exclude_keeps D r T included i j he
        have good := ih (exclude D i j) keep
        simp [good]

def remaining (D : Domains α) (i : α) (row : Finset α) (j : α) : List (Finset α) :=
  if j∈row then (D j).filter (fun s=>decide (i∉s)) else D j

def enumerate (pivot : List α → Domains α → Option (α×α)) (fuel : ℕ) :
    List α → Domains α → ℕ → List (List (Finset α))
  | [],_,need => if need=0 then [[]] else []
  | i::is,D,need =>
    if possible pivot fuel (i::is) D need then
      (D i).flatMap (fun s=>
        (enumerate pivot fuel is (remaining D i s) (need-forks s)).map (fun tails=>s::tails))
    else []

/-- Every asymmetric choice from the row domains that meets the total fork
threshold occurs in the returned list. Each step checks the opposing arc even
when the pair being considered has no ordinary link witnesses. -/
theorem enumerate_complete (pivot : List α → Domains α → Option (α×α)) (fuel : ℕ)
    (T : List α) (D : Domains α) (need : ℕ) (r : α→Finset α)
    (included : ∀ i∈T,r i∈D i) (asym : ∀ i j,j∈r i → i∉r j)
    (enough : need≤score T r) : T.map r ∈ enumerate pivot fuel T D need := by
  induction T generalizing D need with
  | nil =>
    have zero : need=0 := by simpa [score] using enough
    simp [enumerate,zero]
  | cons i is ih =>
    have yes := possible_complete pivot fuel (i::is) D need r included asym enough
    simp only [enumerate,yes,if_true,List.map_cons,List.mem_flatMap]
    refine ⟨r i,included i (.head _),List.mem_map.mpr ⟨is.map r,?_,rfl⟩⟩
    apply ih (remaining D i (r i)) (need-forks (r i))
    · intro j hj
      have has := included j (.tail _ hj)
      by_cases h : j∈r i
      · simp [remaining,h,asym i j h,has]
      · simpa [remaining,h] using has
    · change need≤forks (r i)+score is r at enough
      omega

/-- A finite row roster can discharge the whole search using membership of
the computed output. This implication does not presume that a row with a
submaximal number of destinations can be discarded. -/
theorem roster_covers (pivot : List α → Domains α → Option (α×α)) (fuel : ℕ)
    (T : List α) (D : Domains α) (need : ℕ) (roster : List (List (Finset α)))
    (certificate : (enumerate pivot fuel T D need).all (fun s=>decide (s∈roster))=true)
    (r : α→Finset α) (included : ∀ i∈T,r i∈D i)
    (asym : ∀ i j,j∈r i → i∉r j) (enough : need≤score T r) : T.map r∈roster :=
  of_decide_eq_true (List.all_eq_true.mp certificate _
    (enumerate_complete pivot fuel T D need r included asym enough))

/-- Enumerate finite subsets in a specified order. This list representation
has a computational reduction on explicit vertex labels. -/
def subsets : List α → List (Finset α)
  | [] => [∅]
  | i::is => let tail := subsets is; tail ++ tail.map (insert i)

theorem subsets_complete (T : List α) (s : Finset α) (h : s⊆T.toFinset) :
    s∈subsets T := by
  induction T generalizing s with
  | nil =>
    have empty : s=∅ := by
      ext j
      constructor
      · intro hj
        simpa only [List.toFinset_nil] using h hj
      · simp
    simp [subsets,empty]
  | cons i is ih =>
    simp only [subsets,List.mem_append,List.mem_map]
    by_cases hi : i∈s
    · right
      refine ⟨s.erase i,ih _ ?_,Finset.insert_erase hi⟩
      intro j hj
      obtain ⟨hne,inside⟩ := Finset.mem_erase.mp hj
      exact (Finset.mem_insert.mp (by simpa only [List.toFinset_cons] using h inside)).resolve_left hne
    · left
      apply ih _ 
      intro j hj
      have ne : j≠i := by rintro rfl; exact hi hj
      exact (Finset.mem_insert.mp (by simpa only [List.toFinset_cons] using h hj)).resolve_left ne

def legalDomains (T : List α) (ordinary : α→α→α→Bool) (i : α) : List (Finset α) :=
  (subsets T).filter (fun s=>decide (i∉s ∧ ∀ j∈s, ∀ k∈s, ordinary i j k=false))

theorem ordinary_covers (T : List α) (ordinary : α→α→α→Bool)
    (pivot : List α → Domains α → Option (α×α)) (fuel : ℕ) (need : ℕ)
    (roster : List (List (Finset α))) (ordered : ∀ i : α,i∈T)
    (certificate :
      (enumerate pivot fuel T (legalDomains T ordinary) need).all
        (fun s=>decide (s∈roster))=true)
    (r : α→Finset α) (asym : ∀ i j,j∈r i → i∉r j)
    (fork_free : ∀ i j k,j∈r i → k∈r i → ordinary i j k=false)
    (enough : need≤score T r) : T.map r∈roster := by
  apply roster_covers pivot fuel T (legalDomains T ordinary) need roster certificate r _ asym enough
  intro i _
  have all : r i⊆T.toFinset := fun j _=>List.mem_toFinset.mpr (ordered j)
  have no_loop : i∉r i := fun h=>asym i i h h
  have good : i∉r i ∧ ∀ j∈r i,∀ k∈r i,ordinary i j k=false :=
    ⟨no_loop,fun j hj k hk=>fork_free i j k hj hk⟩
  exact List.mem_filter.mpr ⟨subsets_complete T _ all,decide_eq_true good⟩

/-- Build independent subsets by processing one candidate destination at a time.
Only rows already independent in the tail need to be tested when prepending j. -/
def independentRows (bad : α→α→Bool) : List α → List (Finset α)
  | [] => [∅]
  | j::js =>
    let tail := independentRows bad js
    tail ++ (tail.filter (fun s=>decide (∀ k∈s,bad j k=false))).map (insert j)

theorem independentRows_complete (bad : α→α→Bool) (T : List α) (s : Finset α)
    (part : s⊆T.toFinset) (ok : ∀ j∈s,∀ k∈s,bad j k=false) : s∈independentRows bad T := by
  induction T generalizing s with
  | nil =>
    have empty : s=∅ := by
      ext j
      constructor
      · intro hj
        simpa only [List.toFinset_nil] using part hj
      · simp
    simp [independentRows,empty]
  | cons i is ih =>
    simp only [independentRows,List.mem_append,List.mem_map]
    by_cases hi : i∈s
    · right
      have inc : s.erase i⊆s := Finset.erase_subset i s
      have rest : s.erase i⊆is.toFinset := by
        intro j hj
        obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hj
        exact (Finset.mem_insert.mp (by simpa only [List.toFinset_cons] using part inside)).resolve_left ne
      refine ⟨s.erase i,List.mem_filter.mpr ⟨ih _ rest ?_,?_⟩,Finset.insert_erase hi⟩
      · exact fun j hj k hk=>ok j (inc hj) k (inc hk)
      · exact decide_eq_true (fun k hk=>ok i hi k (inc hk))
    · left
      apply ih _ _ ok
      intro j hj
      have ne : j≠i := by rintro rfl; exact hi hj
      exact (Finset.mem_insert.mp (by simpa only [List.toFinset_cons] using part hj)).resolve_left ne

def capSum (T : List α) (cap : α→ℕ) := (T.map cap).sum

private theorem caps (T : List α) (r : α→Finset α) (cap : α→ℕ)
    (valid : ∀ j,forks (r j)≤cap j) : score T r ≤ capSum T cap := by
  induction T with
  | nil => simp [score,capSum]
  | cons i is ih => exact Nat.add_le_add (valid i) ih

theorem cap_at (T : List α) (r : α→Finset α) (cap : α→ℕ)
    (valid : ∀ j,forks (r j)≤cap j) (i : α) (hi : i∈T) :
    score T r+cap i ≤ capSum T cap+forks (r i) := by
  induction T with
  | nil => simp at hi
  | cons j js ih =>
    change forks (r j)+score js r+cap i ≤ cap j+capSum js cap+forks (r i)
    rcases List.mem_cons.mp hi with eq|mem
    · subst j
      have bound := caps js r cap valid
      omega
    · have bound := ih mem
      have head := valid j
      omega

/-- A local certificate bounds every ordinary-link independent row and lists
all rows that lose at most the global fork slack. A second certificate checks
the resulting small row-domain enumeration. -/
theorem certified_ordinary (T : List α) (ordinary : α→α→α→Bool)
    (ordered : ∀ i : α,i∈T) (D : Domains α) (cap : α→ℕ) (need slack : ℕ)
    (budget : capSum T cap ≤ need+slack)
    (localCert : ∀ i,(independentRows (ordinary i) (T.filter (fun j=>decide (j≠i)))).all
      (fun s=>decide (forks s≤cap i ∧ (cap i≤forks s+slack → s∈D i)))=true)
    (pivot : List α → Domains α → Option (α×α)) (fuel : ℕ) (roster : List (List (Finset α)))
    (globalCert : (enumerate pivot fuel T D need).all (fun z=>decide (z∈roster))=true)
    (r : α→Finset α) (asym : ∀ i j,j∈r i → i∉r j)
    (fork_free : ∀ i j k,j∈r i → k∈r i → ordinary i j k=false)
    (enough : need≤score T r) : T.map r∈roster := by
  have localRow (i : α) : forks (r i)≤cap i ∧ (cap i≤forks (r i)+slack → r i∈D i) := by
    have inc : r i⊆(T.filter (fun j=>decide (j≠i))).toFinset := by
      intro j hj
      have ne : j≠i := by rintro rfl; exact asym i i hj hj
      exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ordered j,decide_eq_true ne⟩)
    have eligible := independentRows_complete (ordinary i) _ _ inc (fun j hj k hk=>fork_free i j k hj hk)
    exact of_decide_eq_true (List.all_eq_true.mp (localCert i) _ eligible)
  apply roster_covers pivot fuel T D need roster globalCert r _ asym enough
  intro i hi
  have bound := cap_at T r cap (fun j=>(localRow j).1) i hi
  exact (localRow i).2 (by omega)

end FleetHelpers.DirectedRowCensus
