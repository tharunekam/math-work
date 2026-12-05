import ReverseCoalescence

namespace TableauFleet

/-- A southeast lattice path with both endpoints recorded. -/
inductive HCOutPath (last : Cell) : Cell → List Cell → Prop
  | done : HCOutPath last last [last]
  | step {a b : Cell} {xs : List Cell} (edge : b = hcRight a ∨ b = hcDown a)
      (tail : HCOutPath last b xs) : HCOutPath last a (a :: xs)

theorem HCOutPath.head_mem {last a : Cell} {xs : List Cell} (h : HCOutPath last a xs) :
    a ∈ xs := by cases h <;> simp

theorem HCOutPath.end_bounds {last a : Cell} {xs : List Cell} (h : HCOutPath last a xs) :
    a.1 ≤ last.1 ∧ a.2 ≤ last.2 := by
  induction h with
  | done => exact ⟨le_rfl,le_rfl⟩
  | step e _ ih =>
    obtain ⟨hx,hy⟩ := ih
    rcases e with rfl | rfl <;> simp only [hcRight,hcDown] at hx hy <;> exact ⟨by omega,by omega⟩

private theorem hcOutStep_arithmetic {a b : Cell} (h : b=hcRight a ∨ b=hcDown a) :
    hcRank b = hcRank a+1 ∧ a.2 ≤ b.2 ∧ b.2 ≤ a.2+1 := by
  rcases h with rfl | rfl <;> simp [hcRank,hcRight,hcDown] <;> omega

/-- Immediately after the first divergent step, the right branch has a
strict lead in column at the same rank. Unit lattice steps could erase this
lead only at a shared vertex. Thus if the other endpoint is no lower than
the right branch's endpoint, the right branch passes strictly east of that
endpoint at its row or higher. -/
theorem hcDivergenceWitness {last other a b : Cell} {xs ys : List Cell}
    (first : HCOutPath last a xs) (second : HCOutPath other b ys)
    (rank : hcRank a = hcRank b) (ahead : b.2 < a.2)
    (disj : ∀ c ∈ xs, c ∉ ys) (ending : other.1 ≤ last.1) :
    ∃ z ∈ xs, other.2 < z.2 ∧ z.1 ≤ other.1 := by
  induction first generalizing b ys with
  | done =>
    have hr := second.end_bounds
    unfold hcRank at rank
    omega
  | @step a a' tail move forward ih =>
    cases second with
    | done =>
      refine ⟨a,List.mem_cons_self, ahead,?_⟩
      unfold hcRank at rank
      omega
    | @step _ b' more move' backward =>
      obtain ⟨hs1,ha1,ha2⟩ := hcOutStep_arithmetic move
      obtain ⟨hs2,hb1,hb2⟩ := hcOutStep_arithmetic move'
      have same : hcRank a' = hcRank b' := by omega
      have separate : ∀ c ∈ tail, c ∉ more := by
        intro c hx hy
        exact disj c (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)
      have different : a' ≠ b' := by
        intro he
        exact separate a' forward.head_mem (by simpa only [he] using backward.head_mem)
      have strict : b'.2 < a'.2 := by
        by_contra hn
        apply different
        exact Prod.ext (by unfold hcRank at same; omega) (by omega)
      obtain ⟨z,hz,hc,hr⟩ := ih backward same strict separate
      exact ⟨z,List.mem_cons_of_mem _ hz,hc,hr⟩

theorem HCOutPath.extend {last a : Cell} {xs : List Cell} (h : HCOutPath last a xs)
    {z : Cell} (e : z=hcRight last ∨ z=hcDown last) :
    HCOutPath z a (xs ++ [z]) := by
  induction h with
  | done => exact HCOutPath.step e HCOutPath.done
  | step dir _ ih => exact HCOutPath.step dir ih

theorem HCBackTrace.outward {p a : Cell} {xs : List Cell} (tr : HCBackTrace p a xs) :
    HCOutPath a p xs.reverse := by
  induction tr with
  | done => exact HCOutPath.done
  | step dir _ ih => simpa only [List.reverse_cons] using ih.extend dir

end TableauFleet
