import SevenCost
import SevenMarkedIncidence
import SevenOptions
import SevenUnique
import SevenSelection

namespace E19Seven

/-- The finite rank-seven search covers every labelled thirteen-point
incidence system satisfying the geometric hypotheses. Its hypotheses use
only point and line incidence, measured line sizes, and the pair budget. -/
theorem registered_geometry_visited (points : List Nat) (inc : Nat → Nat → Bool)
    (on : Nat → Bool) (distinct : points.Nodup) (card : points.length=13)
    (meet : ∀ i j : Nat, i<j → j<6 → ∃ p∈points,inc i p=true ∧ inc j p=true)
    (firstLin : ∀ i j : Nat, i<j → j<6 → ∀ x∈points, ∀ y∈points,
       inc i x=true → inc j x=true → inc i y=true → inc j y=true → x=y)
    (lastLin : ∀ i : Fin 6, ∀ x∈points, ∀ y∈points,
       on x=true → on y=true → inc i.val x=true → inc i.val y=true → x=y)
    (full : ∀ p∈points, signature inc p=0 → on p=true)
    (earlier : ∀ i : Fin 6,3≤points.countP (inc i.val) ∧ points.countP (inc i.val)≤5)
    (last : 3≤points.countP on ∧ points.countP on≤5)
    (budget : ((earlierSizes points inc).map cost).sum + cost (points.countP on)≤23) :
    ∃ cols∈sevenColumns,cols.Perm (points.map (addSeventh (signature inc) on)) := by
  let old := signature inc
  let before := occupiedBase points old
  let low := before.filter (fun x=>!(decide (x∈highSites)))
  let counts := multiplicities low
  let actual := points.map (addSeventh old on)
  obtain ⟨core,found,types⟩ := geometric_six_clique points inc (Nat.le_of_eq card) meet firstLin
  have separate : ∀ x∈points,∀ y∈points,∀ q,q∈pairCells (old x) → q∈pairCells (old y) → x=y := by
    intro x hx y hy q xHit yHit
    have range := List.mem_range.mp (geometric_pair_range (signature_range inc x) xHit)
    have pairBound : ∀ j : Fin 15,(linePairs[j.val]!).1<(linePairs[j.val]!).2 ∧
       (linePairs[j.val]!).2<6 := by decide +kernel
    obtain ⟨lt,hi⟩:=pairBound ⟨q,range⟩
    obtain ⟨xi,xj⟩:=(signature_pair inc x q range).mp xHit
    obtain ⟨yi,yj⟩:=(signature_pair inc y q range).mp yHit
    exact firstLin _ _ lt hi x hx y hy xi xj yi yj
  have fullHigh : core.Perm (before.filter (fun x=>decide (x∈highSites))) := by
    rw [occupied_high,←intersection_multiset points old distinct separate]
    exact types
  have bounded : ∀ x∈before,x≠0 ∧ x<64 := by
    intro x hx
    obtain ⟨mem,nonzero⟩:=List.mem_filter.mp hx
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp mem
    exact ⟨by simpa using nonzero,signature_range inc p⟩
  have base : (baseSites core counts).Perm before := base_recovers before core bounded fullHigh
  have split := observed_base points old on (fun p _=>signature_range inc p) full
  have marked := actual_marking_separate points inc on distinct lastLin
  have physical := base.trans split
  have many : actual.length=13 := by simpa [actual] using card
  have out := observed_outside core counts actual many physical
  have occupied : (baseSites core counts).length≤13 := by
    have eq:=physical.length_eq
    simp only [List.length_append] at eq
    have n:=split_size actual
    change (baseSites core counts).length=(splitColumns actual).marked.length+
      (splitColumns actual).unmarked.length at eq
    omega
  have exactCost := measured_costs core low points inc base
  have lastSize := measured_last_size points old on (fun p _=>signature_range inc p)
  have limit : 2≤cost (points.countP on) := last_cost_min _ last.1 last.2
  have previous : spentCost core counts+2≤23 := by
    change spentCost core (multiplicities low)+2≤23
    rw [exactCost]
    omega
  have unique : core.Nodup := types.nodup_iff.mpr (distinctRows_nodup _)
  have high : ∀ p∈core,p∈highSites := fun p hp=>
    ((type_mem points old p).mp (types.mem_iff.mp hp)).2
  refine geometry_plan_coverage core counts actual found (fits_from_geometry core low points inc base earlier)
    occupied previous (options_distinct core counts unique high) marked.1 ?_ marked.2 physical out ?_ ?_ ?_
  · intro p hp
    apply base_in_options core counts p
    exact physical.mem_iff.mpr (List.mem_append_left _ hp)
  · rw [lastSize]
    exact last.1
  · rw [lastSize]
    exact last.2
  · change spentCost core (multiplicities low)+cost
       ((splitColumns actual).marked.length+(splitColumns actual).newPoints)≤23
    rw [exactCost,lastSize]
    exact budget

end E19Seven
#print axioms E19Seven.registered_geometry_visited
