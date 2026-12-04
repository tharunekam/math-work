import GateEventEnvelope

/- Source section GateRunCheck. -/

open Finset
namespace IndependentCoins489584.GateEvents

def bill (v : List ℤ) (W : ℕ) (x : ℤ) : ℕ :=
  (v.filter (fun e => decide (x ≤ e ∧ e < x+W))).length

theorem gridWeight_le_bill (v : List ℤ) (W : ℕ) (x : ℤ) :
    gridWeight v.toFinset W x ≤ bill v W x := by
  let f := fun e : ℤ => decide (x ≤ e ∧ e < x+W)
  have le := (v.filter f).toFinset_card_le
  simpa [gridWeight,bill,List.toFinset_filter,f] using le

abbrev EventTable := List (ℤ × ℕ)
def values (pts : EventTable) : List ℤ := pts.map Prod.fst

def checkedPoints (pts : EventTable) (W : ℕ) : Bool :=
  pts.all (fun p => decide (bill (values pts) W p.1 ≤ p.2))

def checkedRun (pts : EventTable) (W d : ℕ) (r : WeightRun) : Bool :=
  decide (bill (values pts) W (r.hi+d-1) ≤ r.height) &&
  pts.all (fun p => decide (¬ (r.lo ≤ p.1 ∧ p.1 ≤ r.hi+d-1) ∨ p.2 ≤ r.height))

theorem checkedRun_sound (pts : EventTable) (W d : ℕ) (r : WeightRun) (a x : ℤ)
    (table : checkedPoints pts W = true) (checked : checkedRun pts W d r = true)
    (ha : r.lo ≤ a) (hz : a ≤ r.hi) (ax : a ≤ x) (xd : x < a+d) :
    gridWeight (values pts).toFinset W x ≤ r.height := by
  simp only [checkedPoints,List.all_eq_true,decide_eq_true_eq] at table
  simp only [checkedRun,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at checked
  apply run_bounds_bin _ W d r a x ha hz ax xd
  · exact (gridWeight_le_bill _ _ _).trans checked.1
  · intro e he lo hi
    have em : e ∈ pts.map Prod.fst := List.mem_toFinset.mp he
    obtain ⟨p,hp,ep⟩ := List.mem_map.mp em
    obtain ⟨e',b⟩ := p
    change e'=e at ep
    subst e'
    exact ((gridWeight_le_bill _ _ _).trans (table _ hp)).trans (by
      have h := checked.2 _ hp
      simpa [lo,hi] using h)

def boundsChecked (pts : EventTable) (W d : ℕ) (lo hi : ℤ) : Bool :=
  pts.all (fun p => decide (lo+d+W-2 ≤ p.1 ∧ p.1 ≤ hi))

/-- Complete finite transfer from a supplied upper-envelope certificate to
all possible reflected integer center coordinates and all bin starts. -/
theorem checked_envelope (pts : EventTable) (rs : List WeightRun) (W d : ℕ)
    (lo hi : ℤ) (table : checkedPoints pts W=true) (support : boundsChecked pts W d lo hi=true)
    (covers : runsCover lo hi rs=true) (good : rs.all (checkedRun pts W d)=true)
    (a x : ℤ) (ax : a ≤ x) (xd : x < a+d) :
    gridWeight (values pts).toFinset W x ≤ runBound rs a := by
  classical
  by_cases has : 0 < gridWeight (values pts).toFinset W x
  · obtain ⟨e,he⟩ := Finset.card_pos.mp has
    obtain ⟨em,xe,ew⟩ := Finset.mem_filter.mp he
    have m : e ∈ pts.map Prod.fst := List.mem_toFinset.mp em
    obtain ⟨p,pm,pval⟩ := List.mem_map.mp m
    have sup := (List.all_eq_true.mp support) p pm
    simp only [decide_eq_true_eq] at sup
    obtain ⟨r,mem,al,ar⟩ := runsCover_sound covers (a := a) (by omega) (by omega)
    exact (checkedRun_sound pts W d r a x table (List.all_eq_true.mp good r mem) al ar ax xd).trans
      (le_runBound mem al ar)
  · omega

end IndependentCoins489584.GateEvents

#print axioms IndependentCoins489584.GateEvents.gridWeight_le_bill
#print axioms IndependentCoins489584.GateEvents.checked_envelope

/- Source section GateResiduals. -/

open Finset
namespace IndependentCoins489584.GateEvents

/-- All distinct masks of weight at most two with exponents strictly below n.
The nested range enumerates every possible lower exponent once. -/
def twoMasks (n : ℕ) : List ℤ :=
  0 :: (List.range n).flatMap (fun j =>
      (2:ℤ)^j :: (List.range j).map (fun i => (2:ℤ)^j + 2^i))

/-- Every residual formed from at most two powers through 2^s; the
only possible carry beyond that prefix is the terminal double 2·2^s. -/
def twoResiduals (s : ℕ) : List ℤ := twoMasks (s+1) ++ [(2:ℤ)^(s+1)]

theorem zero_twoMasks (n : ℕ) : (0:ℤ) ∈ twoMasks n := by simp [twoMasks]

theorem single_twoMasks {i n : ℕ} (h : i<n) : (2:ℤ)^i ∈ twoMasks n := by
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  exact ⟨i,List.mem_range.mpr h,List.mem_cons_self⟩

theorem pair_twoMasks {i j n : ℕ} (h : i<j) (hj : j<n) :
    (2:ℤ)^j+2^i ∈ twoMasks n := by
  apply List.mem_cons_of_mem
  apply List.mem_flatMap.mpr
  exact ⟨j,List.mem_range.mpr hj,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)⟩

theorem zero_twoResiduals (s : ℕ) : (0:ℤ) ∈ twoResiduals s :=
  List.mem_append_left _ (zero_twoMasks _)

theorem single_twoResiduals {i s : ℕ} (h : i≤s) : (2:ℤ)^i ∈ twoResiduals s :=
  List.mem_append_left _ (single_twoMasks (by omega : i<s+1))

theorem pair_twoResiduals {i j s : ℕ} (hi : i≤s) (hj : j≤s) :
    (2:ℤ)^i + 2^j ∈ twoResiduals s := by
  rcases lt_trichotomy i j with lt | eq | gt
  · rw [add_comm]
    exact List.mem_append_left _ (pair_twoMasks lt (by omega : j<s+1))
  · subst j
    by_cases isTop : i=s
    · subst i
      simp [twoResiduals,pow_succ,mul_two]
    · have eq : (2:ℤ)^i+2^i=2^(i+1) := by rw [pow_succ,mul_two]
      rw [eq]
      exact single_twoResiduals (by omega)
  · exact List.mem_append_left _ (pair_twoMasks gt (by omega : i<s+1))

theorem gridWeight_mono {E F : Finset ℤ} (sub : E ⊆ F) (W : ℕ) (x : ℤ) :
    gridWeight E W x ≤ gridWeight F W x := by
  apply card_le_card
  intro z hz
  obtain ⟨mem,bounds⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨sub mem,bounds⟩

end IndependentCoins489584.GateEvents

#print axioms IndependentCoins489584.GateEvents.pair_twoMasks
#print axioms IndependentCoins489584.GateEvents.pair_twoResiduals

/- Source section GateGapWitness. -/

open Finset
namespace IndependentCoins489584.GateEvents

def witnessGap (p : ℤ × ℤ) : ℕ := (p.1-p.2).toNat

def pairsValid (s : ℕ) (pairs : List (ℤ × ℤ)) : Bool :=
  pairs.all fun p => decide (p.1 ∈ twoMasks s ∧ p.2 ∈ twoMasks s ∧ p.2 < p.1)

def classified (d : ℕ) (allowed : List ℕ) (pairs : List (ℤ × ℤ)) : Bool :=
  (List.range d).all fun g => decide (g=0 ∨ g∈allowed ∨ g∈pairs.map witnessGap)

theorem short_gap_in_table (s d : ℕ) (allowed : List ℕ) (pairs : List (ℤ × ℤ))
    (valid : pairsValid s pairs=true) (complete : classified d allowed pairs=true)
    (C : Finset ℤ)
    (avoid : ∀ x ∈ C, ∀ y ∈ C, x<y → ∀ u ∈ twoMasks s, ∀ v ∈ twoMasks s, u-v≠y-x)
    (x : ℤ) (hx : x∈C) (y : ℤ) (hy : y∈C) (xy : x<y) (small : (y-x).toNat<d) :
    (y-x).toNat ∈ allowed.toFinset := by
  have vs := List.all_eq_true.mp valid
  have complete' := List.all_eq_true.mp complete _ (List.mem_range.mpr small)
  simp only [decide_eq_true_eq] at vs complete'
  rcases complete' with stop | ok | conflict
  · omega
  · exact List.mem_toFinset.mpr ok
  · obtain ⟨p,hp,eq⟩ := List.mem_map.mp conflict
    have hp' := vs _ hp
    change p.1 ∈ twoMasks s ∧ p.2 ∈ twoMasks s ∧ p.2 < p.1 at hp'
    have no := avoid x hx y hy xy p.1 hp'.1 p.2 hp'.2.1
    unfold witnessGap at eq
    omega

end IndependentCoins489584.GateEvents

#print axioms IndependentCoins489584.GateEvents.short_gap_in_table
