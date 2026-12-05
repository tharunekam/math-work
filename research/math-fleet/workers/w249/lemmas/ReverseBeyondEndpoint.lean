import ReverseCandidateOrder

namespace TableauFleet

theorem HCOutPath.bounds_at {a e : Cell} {xs : List Cell} (tr : HCOutPath e a xs)
    {z : Cell} (hz : z ∈ xs) : a.1 ≤ z.1 ∧ a.2 ≤ z.2 ∧ z.1 ≤ e.1 ∧ z.2 ≤ e.2 := by
  induction tr with
  | done =>
    have h := List.mem_singleton.mp hz
    subst z
    exact ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩
  | @step a b tail mv tr ih =>
    rcases List.mem_cons.mp hz with rfl | hm
    · obtain ⟨er,ec⟩ := (HCOutPath.step mv tr).end_bounds
      exact ⟨le_rfl,le_rfl,er,ec⟩
    · obtain ⟨br,bc,er,ec⟩ := ih hm
      rcases mv with rfl | rfl <;> simp only [hcRight,hcDown] at br bc <;>
        exact ⟨by omega,by omega,er,ec⟩

theorem HCOutPath.until {a e : Cell} {xs : List Cell} (tr : HCOutPath e a xs)
    {z : Cell} (hz : z ∈ xs) :
    ∃ ys : List Cell, HCOutPath z a ys ∧ ∀ c ∈ ys, c ∈ xs := by
  induction tr with
  | done =>
    have h := List.mem_singleton.mp hz
    subst z
    exact ⟨_,HCOutPath.done,fun _ h => h⟩
  | @step u v tail mv child ih =>
    rcases List.mem_cons.mp hz with he | hm
    · subst z
      exact ⟨[u],HCOutPath.done,fun _ h => List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h))⟩
    · obtain ⟨ys,path,sub⟩ := ih hm
      refine ⟨u::ys,HCOutPath.step mv path,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (sub c h)

private theorem hcKey_step_right {e a : Cell} {xs : List Cell} (tr : HCOutPath e (hcRight a) xs) :
    hcPathKeyAux (a::xs) = 0::hcPathKeyAux xs := by
  obtain ⟨tail,rfl⟩ := tr.head
  simp [hcPathKeyAux,hcRight]

private theorem hcKey_step_down {e a : Cell} {xs : List Cell} (tr : HCOutPath e (hcDown a) xs) :
    hcPathKeyAux (a::xs) = 2::hcPathKeyAux xs := by
  obtain ⟨tail,rfl⟩ := tr.head
  simp [hcPathKeyAux,hcDown]

/-- A vertex of another actual candidate path strictly east of the selected
endpoint must be strictly below that endpoint. This also controls the
initial section of a later candidate starting outside the selected columns. -/
theorem hcOrdered_beyond {last other root : Cell} {xs ys : List Cell}
    (first : HCOutPath last root xs) (second : HCOutPath other root ys)
    (sep : HCNoJoin xs ys) (order : compare (hcPathKeyAux xs) (hcPathKeyAux ys) ≠ .gt)
    {z : Cell} (hz : z ∈ ys) (beyond : last.2 < z.2) : last.1 < z.1 := by
  induction first generalizing other ys with
  | done =>
    cases second with
    | done =>
      have h := List.mem_singleton.mp hz
      subst z
      omega
    | @step a b tail mv child =>
      rcases List.mem_cons.mp hz with rfl | hm
      · omega
      rcases mv with rfl | rfl
      · rw [hcKey_step_right child] at order
        exact (order rfl).elim
      · have lower := (child.bounds_at hm).1
        exact lower
  | @step a b rest mv child ih =>
    have bound := (HCOutPath.step mv child).end_bounds.2
    cases second with
    | done =>
      have h := List.mem_singleton.mp hz
      subst z
      omega
    | @step _ b' more mv' child' =>
      rcases List.mem_cons.mp hz with rfl | hm
      · omega
      have shared := sep.tails
      rcases mv with rfl | rfl <;> rcases mv' with rfl | rfl
      · rw [hcKey_step_right child,hcKey_step_right child'] at order
        exact ih child' shared order hm
      · have ne : hcRight a ≠ hcDown a := by
          intro he
          have e := congrArg Prod.fst he
          change a.1=a.1+1 at e
          omega
        have dis := hcNoJoin_disjoint shared child child' ne
        obtain ⟨front,tr,sub⟩ := child'.until hm
        by_contra hn
        have hrow : z.1 ≤ last.1 := by omega
        have rank : hcRank (hcRight a) = hcRank (hcDown a) := by simp [hcRank,hcRight,hcDown]; omega
        obtain ⟨w,hw,east,_⟩ := hcDivergenceWitness child tr rank (Nat.lt_succ_self _)
          (fun c hc hcf => dis c hc (sub c hcf)) hrow
        have cap := (child.bounds_at hw).2.2.2
        omega
      · rw [hcKey_step_down child,hcKey_step_right child'] at order
        exact (order rfl).elim
      · rw [hcKey_step_down child,hcKey_step_down child'] at order
        exact ih child' shared order hm

theorem hcOther_beyond_endpoint {s : Finset Cell} {t : HCGrid} {p a b z : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath s t p n a = some xs)
    (hy : hcBackPath s t p k b = some ys) (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt)
    (hz : z ∈ ys) (beyond : a.2 < z.2) : a.1 < z.1 :=
  hcOrdered_beyond (hcBackPath_trace _ _ _ _ _ _ hx).outward
    (hcBackPath_trace _ _ _ _ _ _ hy).outward (hcActual_noJoin hx hy) order
    (List.mem_reverse.mpr hz) beyond

end TableauFleet
