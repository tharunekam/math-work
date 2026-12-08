module
public import WitegForest
@[expose] public section

namespace WitegRejectedDispatch
open WitegForest

def capacityFrom (c : Config) (L : Nat) (tags : List Nat) (future : List Pair) : Fraction :=
  let charged := future.filterMap fun (p,d) =>
    if 1 < d then some (p,leastTag d tags) else none
  Fraction.product (tags.map fun q =>
    let defaultFloor := min (64*L) (2*q*min L c.Z - 1)
    let floor := charged.foldl (fun acc (p,q') => if q == q' then min acc p else acc) defaultFloor
    ceiling (max L (max (2*q-1) floor)))

theorem capacity_from_slabs (c : Config) (L : Nat) (tags : List Nat)
    (s0 s1 s2 s3 s4 s5 : List Pair)
    (h0 : candidates c (L*1) tags = s0) (h1 : candidates c (L*2) tags = s1)
    (h2 : candidates c (L*4) tags = s2) (h3 : candidates c (L*8) tags = s3)
    (h4 : candidates c (L*16) tags = s4) (h5 : candidates c (L*32) tags = s5) :
    capacity c L tags = capacityFrom c L tags (s0 ++ (s1 ++ (s2 ++ (s3 ++ (s4 ++ s5))))) := by
  change capacityFrom c L tags (candidates c (L*1) tags ++ (candidates c (L*2) tags ++
    (candidates c (L*4) tags ++ (candidates c (L*8) tags ++ (candidates c (L*16) tags ++
    (candidates c (L*32) tags ++ [])))))) = _
  rw [h0,h1,h2,h3,h4,h5,List.append_nil]

def nextStates (s : State) (L : Nat) (ps : List Pair) : List (Option State) :=
  let pool := s.tags.prod
  let choices := WitegFiniteAbundance.admissibleChoices pool ps
  choices.map fun chosen =>
    let left := pool / (chosen.map Prod.snd).prod
    let (remainder, keep) := consume s.tags left
    let donors := chosen.map Prod.fst
    if remainder != 1 then none else
      some ⟨2*L, (donors++keep).mergeSort, s.ratio.mul (Fraction.product (donors.map factor))⟩

def jumpOf (s : State) : Nat :=
  WitegSlabJump.jump s.lower (s.ratio.num*target.den) (s.ratio.den*target.num)

theorem lower_decision (c : Config) (s : State) (h : s.ratio.lt target = false) :
    dispatch c s = .lower := by simp [dispatch,h]

theorem upper_decision (c : Config) (s : State) (L : Nat) (t a : Fraction)
    (hlo : s.ratio.lt target = true) (hj : jumpOf s = L)
    (ht : terminalCap c L = t) (ha : capacity c L s.tags = a)
    (hhi : (Fraction.product [s.ratio,c.base,t,a]).lt target = true) :
    dispatch c s = .upper := by
  simp only [dispatch,hlo,Bool.not_true,Bool.false_eq_true,if_false]
  change (if (Fraction.product [s.ratio,c.base,terminalCap c (jumpOf s),
    capacity c (jumpOf s) s.tags]).lt target then _ else _) = _
  rw [hj,ht,ha,hhi]
  rfl

theorem children_decision (c : Config) (s : State) (L : Nat) (t a : Fraction) (ps : List Pair)
    (hlo : s.ratio.lt target = true) (hj : jumpOf s = L)
    (ht : terminalCap c L = t) (ha : capacity c L s.tags = a)
    (hhi : (Fraction.product [s.ratio,c.base,t,a]).lt target = false)
    (hcut : (if c.residue then decide (2*L > 4*c.Z - 1) else decide (L ≥ c.Z)) = false)
    (hc : candidates c L s.tags = ps) :
    dispatch c s = .children (nextStates s L ps) := by
  simp only [dispatch,hlo,Bool.not_true,Bool.false_eq_true,if_false]
  unfold jumpOf at hj
  rw [hj,ht,ha,hhi]
  simp only [Bool.false_eq_true,if_false]
  have hcut' : ¬ (if c.residue then 2*L > 4*c.Z-1 else L ≥ c.Z) := by
    split <;> rename_i h <;> simp_all
  rw [if_neg hcut',hc]
  rfl

theorem visit_lower (c : Config) (s : State) (d : Nat) (h : dispatch c s = .lower) :
    (visit c (d+1) s).unresolved = 0 := by
  change (WitegTreeTraversal.visit (dispatch c) (d+1) s).unresolved = 0
  rw [WitegTreeTraversal.visit,h]

theorem visit_upper (c : Config) (s : State) (d : Nat) (h : dispatch c s = .upper) :
    (visit c (d+1) s).unresolved = 0 := by
  change (WitegTreeTraversal.visit (dispatch c) (d+1) s).unresolved = 0
  rw [WitegTreeTraversal.visit,h]

theorem visit_children (c : Config) (s : State) (d : Nat) (xs : List (Option State))
    (h : dispatch c s = .children xs)
    (hx : (WitegTreeTraversal.childrenCount (visit c d) xs).unresolved = 0) :
    (visit c (d+1) s).unresolved = 0 := by
  change (WitegTreeTraversal.visit (dispatch c) (d+1) s).unresolved = 0
  rw [WitegTreeTraversal.visit,h]
  exact Nat.zero_add _ |>.trans hx

theorem cons_closed (f : State → Count) (s : State) (xs : List (Option State))
    (h : (f s).unresolved = 0) (ht : (WitegTreeTraversal.childrenCount f xs).unresolved = 0) :
    (WitegTreeTraversal.childrenCount f (.some s :: xs)).unresolved = 0 := by
  change (f s).unresolved + (WitegTreeTraversal.childrenCount f xs).unresolved = 0
  rw [h,ht]

end WitegRejectedDispatch
