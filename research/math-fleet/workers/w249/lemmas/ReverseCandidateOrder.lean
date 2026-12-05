import ReverseDivergence

namespace TableauFleet

/-- The prefixes from a common pivot agree up to every shared vertex. -/
def HCNoJoin (xs ys : List Cell) : Prop :=
  ∀ (a b c d : List Cell) (z : Cell), xs = a ++ z :: c → ys = b ++ z :: d → a=b

theorem hcActual_noJoin {s : Finset Cell} {t : HCGrid} {p x y : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath s t p n x = some xs)
    (hy : hcBackPath s t p k y = some ys) : HCNoJoin xs.reverse ys.reverse := by
  intro a b c d z e₁ e₂
  have h₁ : xs = c.reverse ++ z :: a.reverse := by
    simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse e₁
  have h₂ : ys = d.reverse ++ z :: b.reverse := by
    simpa [List.reverse_append,List.append_assoc] using congrArg List.reverse e₂
  have h := hcBackPath_coalesce (h₁ ▸ hx) (h₂ ▸ hy)
  simpa using congrArg List.reverse h

theorem HCNoJoin.tails {z : Cell} {xs ys : List Cell} (h : HCNoJoin (z::xs) (z::ys)) :
    HCNoJoin xs ys := by
  intro a b c d v hx hy
  have hh := h (z::a) (z::b) c d v (congrArg (z :: ·) hx) (congrArg (z :: ·) hy)
  exact (List.cons.inj hh).2

theorem HCOutPath.head {last a : Cell} {xs : List Cell} (h : HCOutPath last a xs) :
    ∃ rest, xs=a::rest := by cases h <;> exact ⟨_,rfl⟩

theorem hcNoJoin_disjoint {a b last other : Cell} {xs ys : List Cell}
    (h : HCNoJoin xs ys) (hp : HCOutPath last a xs) (hq : HCOutPath other b ys)
    (ne : a≠b) : ∀ z ∈ xs, z ∉ ys := by
  intro z hx hy
  obtain ⟨as,cs,e₁⟩ := List.mem_iff_append.mp hx
  obtain ⟨bs,ds,e₂⟩ := List.mem_iff_append.mp hy
  have same := h as bs cs ds z e₁ e₂
  subst bs
  obtain ⟨us,hu⟩ := hp.head
  obtain ⟨vs,hv⟩ := hq.head
  have h₁ := hu.symm.trans e₁
  have h₂ := hv.symm.trans e₂
  apply ne
  cases as with
  | nil => exact (List.cons.inj h₁).1.trans (List.cons.inj h₂).1.symm
  | cons w more => exact (List.cons.inj h₁).1.trans (List.cons.inj h₂).1.symm

private theorem hcEastKey {last a : Cell} {xs : List Cell} (h : HCOutPath last (hcRight a) xs) :
    hcPathKeyAux (a :: xs) = 0 :: hcPathKeyAux xs := by
  obtain ⟨rest,rfl⟩ := h.head
  simp [hcPathKeyAux,hcRight]

private theorem hcSouthKey {last a : Cell} {xs : List Cell} (h : HCOutPath last (hcDown a) xs) :
    hcPathKeyAux (a :: xs) = 2 :: hcPathKeyAux xs := by
  obtain ⟨rest,rfl⟩ := h.head
  simp [hcPathKeyAux,hcDown]

/-- The least actual reverse path passes strictly east of every earlier-row
candidate at that candidate's row or higher. At a prefix ending inside the
selected path the terminal digit falls strictly between east and south. -/
theorem hcOrderedWitness {last other root : Cell} {xs ys : List Cell}
    (first : HCOutPath last root xs) (second : HCOutPath other root ys)
    (sep : HCNoJoin xs ys) (order : compare (hcPathKeyAux xs) (hcPathKeyAux ys) ≠ .gt)
    (height : other.1 < last.1) : ∃ z ∈ xs, other.2 < z.2 ∧ z.1 ≤ other.1 := by
  induction first generalizing other ys with
  | done =>
    have lo := second.end_bounds
    omega
  | @step a b rest move firstTail ih =>
    cases second with
    | done =>
      rcases move with rfl | rfl
      · exact ⟨hcRight a,List.mem_cons_of_mem _ firstTail.head_mem,Nat.lt_succ_self _,le_rfl⟩
      · rw [hcSouthKey firstTail] at order
        exact (order rfl).elim
    | @step _ b' more move' secondTail =>
      have shared := sep.tails
      rcases move with rfl | rfl <;> rcases move' with rfl | rfl
      · rw [hcEastKey firstTail,hcEastKey secondTail] at order
        obtain ⟨z,hz,hy,hr⟩ := ih secondTail shared order height
        exact ⟨z,List.mem_cons_of_mem _ hz,hy,hr⟩
      · have ne : hcRight a ≠ hcDown a := by
          intro he
          have e := congrArg Prod.fst he
          change a.1=a.1+1 at e
          omega
        have dis := hcNoJoin_disjoint shared firstTail secondTail ne
        have rank : hcRank (hcRight a) = hcRank (hcDown a) := by
          simp [hcRank, hcRight, hcDown]
          omega
        obtain ⟨z,hz,hy,hr⟩ := hcDivergenceWitness firstTail secondTail rank
          (Nat.lt_succ_self _) dis height.le
        exact ⟨z,List.mem_cons_of_mem _ hz,hy,hr⟩
      · rw [hcSouthKey firstTail,hcEastKey secondTail] at order
        exact (order rfl).elim
      · rw [hcSouthKey firstTail,hcSouthKey secondTail] at order
        obtain ⟨z,hz,hy,hr⟩ := ih secondTail shared order height
        exact ⟨z,List.mem_cons_of_mem _ hz,hy,hr⟩

theorem hcEarlier_path_east {s : Finset Cell} {t : HCGrid} {p a other : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath s t p n a = some xs)
    (hy : hcBackPath s t p k other = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : other.1 < a.1) :
    ∃ z ∈ xs, other.2 < z.2 ∧ z.1 ≤ other.1 := by
  obtain ⟨z,hz,hy',hr⟩ := hcOrderedWitness (hcBackPath_trace _ _ _ _ _ _ hx).outward
    (hcBackPath_trace _ _ _ _ _ _ hy).outward (hcActual_noJoin hx hy) order height
  exact ⟨z,List.mem_reverse.mp hz,hy',hr⟩

end TableauFleet
