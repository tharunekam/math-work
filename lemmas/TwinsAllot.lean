import TwinsAlign

/-! # Consecutive indices for all still unassigned depth-four leaves
Session sess-20261210-0059-a615. -/
namespace Cage70.Twins
open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance

def busy (M : Mat) (s : Bool) (i : Fin 12) : Bool :=
  decide (∃ j : I, orient M s (slot i) j = true ∧ wing M s (slot i) j = i)

def need (b : Bool) (M : Mat) (s : Bool) (i : Fin 12) : ℕ :=
  if branch b i then (if busy M s i then 1 else 2) else 0

def prefixSum (f : Fin 12 → ℕ) (i : Fin 12) : ℕ :=
  ∑ u : Fin 12, if u < i then f u else 0

def nextLabel (n : ℕ) : V := if n = 13 then 10 else Fin.ofNat 35 (22 + n)

def allot (b : Bool) (M : Mat) (s : Bool) (i : Fin 12) : Finset V :=
  (range (need b M s i)).image fun k => nextLabel (prefixSum (need b M s) i + k)

variable {b : Bool} {R : Inc} {M : Mat}

theorem amount_le (h : ValidInc 35 R) (t : Trees b R) (al : Positioned b R M)
    (s : Bool) (i : Fin 12) :
    need b M s i ≤ (univ.filter fun x => Down b R s i x ∧ fresh b x).card := by
  let D := univ.filter (Down b R s i)
  let U := univ.filter (fun x => Down b R s i x ∧ fresh b x)
  have two : D.card = 2 := down_two h t s i
  unfold need
  by_cases a : branch b i
  · rw [if_pos a]
    by_cases seen : ∃ j, Meet b R s i j
    · obtain ⟨j,m⟩ := seen
      have occ : busy M s i = true := by
        obtain ⟨e,u,_⟩ := (al _ _ _).mp m
        exact decide_eq_true ⟨slot j,e,u.symm⟩
      have sub : D ⊆ insert (leaf b j) U := by
        intro y hy
        have dy := (mem_filter.mp hy).2
        rcases Down.cases h t dy a with f|⟨k,g,rfl⟩
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,dy,f⟩)
        · exact mem_insert.mpr (Or.inl (congrArg (leaf b) (m.right_unique h t g).symm))
      have count := (card_le_card sub).trans (card_insert_le _ _)
      rw [if_pos occ]
      change 1 ≤ U.card
      omega
    · have sub : D ⊆ U := by
        intro x hx
        have d := (mem_filter.mp hx).2
        refine mem_filter.mpr ⟨mem_univ _,d,?_⟩
        rcases Down.cases h t d a with e|⟨j,m,_⟩
        · exact e
        · exact (seen ⟨j,m⟩).elim
      have le := card_le_card sub
      change (if busy M s i then 1 else 2) ≤ U.card
      split <;> omega
  · rw [if_neg a]
    exact Nat.zero_le _

theorem total_le (h : ValidInc 35 R) (t : Trees b R) (al : Positioned b R M) (s : Bool) :
    ∑ i, need b M s i ≤ if b then 14 else 13 := by
  let A (i : Fin 12) := univ.filter (fun x => Down b R s i x ∧ fresh b x)
  have eq : (univ.biUnion A).card = ∑ i, (A i).card := by
    apply card_biUnion
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ a d =>
      ne (Down.unique h t (mem_filter.mp a).2.1 (mem_filter.mp d).2.1)
  have sub : univ.biUnion A ⊆ univ.filter (fresh b) := by
    intro x hx
    obtain ⟨i,_,e⟩ := mem_biUnion.mp hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.2⟩
  calc
    _ ≤ ∑ i, (A i).card := sum_le_sum (fun i _ => amount_le h t al s i)
    _ = _ := eq.symm
    _ ≤ _ := card_le_card sub
    _ = _ := by cases b <;> decide

lemma prefix_span (f : Fin 12 → ℕ) (i : Fin 12) :
    prefixSum f i + f i = ∑ u : Fin 12, if u ≤ i then f u else 0 := by
  unfold prefixSum
  have one : f i = ∑ u : Fin 12, if u = i then f u else 0 := by simp
  conv_lhs => rhs; rw [one]
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun u _ => by split_ifs <;> omega)

lemma label_range (b : Bool) (x : ℕ) (lt : x < if b then 14 else 13) :
    fresh b (nextLabel x) := by
  cases b <;> norm_num at lt <;> interval_cases x <;> decide

lemma label_inj (x y : ℕ) (a : x < 14) (c : y < 14) (e : nextLabel x = nextLabel y) :
    x = y := by
  have h : ∀ i j : Fin 14, nextLabel i.val = nextLabel j.val → i.val = j.val := by decide
  exact h ⟨x,a⟩ ⟨y,c⟩ e

lemma field_bound (h : ValidInc 35 R) (t : Trees b R) (al : Positioned b R M) (s : Bool)
    (i : Fin 12) {n : ℕ} (hn : n < need b M s i) :
    prefixSum (need b M s) i + n < if b then 14 else 13 := by
  apply lt_of_lt_of_le (Nat.add_lt_add_left hn _)
  rw [prefix_span]
  exact (sum_le_sum (fun j _ => show (if j ≤ i then need b M s j else 0) ≤
    need b M s j by split <;> omega)).trans (total_le h t al s)

theorem allot_fresh (h : ValidInc 35 R) (t : Trees b R) (al : Positioned b R M)
    (s : Bool) (i : Fin 12) (x : V) (hx : x ∈ allot b M s i) : fresh b x := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  exact label_range b _ (field_bound h t al s i (mem_range.mp hn))

theorem allot_disjoint (h : ValidInc 35 R) (t : Trees b R) (al : Positioned b R M)
    (s : Bool) (i j : Fin 12) (x : V) (hi : x ∈ allot b M s i) (hj : x ∈ allot b M s j) : i = j := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,ev⟩ := mem_image.mp hj
  have lu := mem_range.mp hu
  have lv := mem_range.mp hv
  have eq := label_inj _ _ ((field_bound h t al s j lv).trans_le (by split <;> decide))
    ((field_bound h t al s i lu).trans_le (by split <;> decide)) ev
  have mono (a d : Fin 12) (lt : a < d) :
      prefixSum (need b M s) a + need b M s a ≤ prefixSum (need b M s) d := by
    rw [prefix_span,prefixSum]
    apply sum_le_sum
    intro z _
    split_ifs <;> omega
  rcases lt_trichotomy i j with l|e|g
  · have := mono _ _ l
    omega
  · exact e
  · have := mono _ _ g
    omega

end Cage70.Twins
#print axioms Cage70.Twins.amount_le
#print axioms Cage70.Twins.total_le
#print axioms Cage70.Twins.allot_fresh
#print axioms Cage70.Twins.allot_disjoint
