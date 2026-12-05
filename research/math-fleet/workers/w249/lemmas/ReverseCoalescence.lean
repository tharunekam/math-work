import ReverseTrace

namespace TableauFleet

def hcBackNext (s : Finset Cell) (t : HCGrid) (p a : Cell) : Option Cell :=
  if a.1 < p.1 ∨ a.2 < p.2 then none else
    match hcBackDir s t p a with
    | .stop => none
    | .right => some (a.1,a.2-1)
    | .down => some (a.1-1,a.2)

theorem hcBackPath_succ (s : Finset Cell) (t : HCGrid) (p a : Cell) (n : ℕ) :
    hcBackPath s t p (n+1) a =
      if a=p then some [a] else
        (hcBackNext s t p a).bind (fun b => (hcBackPath s t p n b).map (a :: ·)) := by
  by_cases hp : a=p
  · simp [hcBackPath,hp]
  by_cases bad : a.1 < p.1 ∨ a.2 < p.2
  · simp [hcBackPath,hcBackNext,hp,bad]
  cases dir : hcBackDir s t p a <;> unfold hcBackDir at dir <;>
    simp [hcBackPath,hcBackNext,hcBackDir,hp,bad,dir]

theorem hcBackPath_at_pivot (s : Finset Cell) (t : HCGrid) (p : Cell) (n : ℕ) :
    hcBackPath s t p n p = some [p] := by
  cases n <;> simp [hcBackPath]

private theorem hcMapCons_unique {z : Cell} {a b : Option (List Cell)} {xs ys : List Cell}
    (hx : a.map (z :: ·) = some xs) (hy : b.map (z :: ·) = some ys)
    (h : ∀ u v, a=some u → b=some v → u=v) : xs=ys := by
  cases ha : a with
  | none => simp [ha] at hx
  | some u =>
    cases hb : b with
    | none => simp [hb] at hy
    | some v =>
      have hu : z::u = xs := by simpa [ha] using hx
      have hv : z::v = ys := by simpa [hb] using hy
      rw [←hu,←hv,h u v ha hb]

/-- Independently successful scans from the same vertex trace the identical
suffix even if they started with different remaining fuel. -/
theorem hcBackPath_unique (s : Finset Cell) (t : HCGrid) (p : Cell)
    (n k : ℕ) (a : Cell) (xs ys : List Cell)
    (hx : hcBackPath s t p n a = some xs) (hy : hcBackPath s t p k a = some ys) :
    xs=ys := by
  induction n generalizing k a xs ys with
  | zero =>
    by_cases hp : a=p
    · subst a
      rw [hcBackPath_at_pivot] at hx hy
      exact Option.some.inj (hx.symm.trans hy)
    · simp [hcBackPath,hp] at hx
  | succ n ih =>
    by_cases hp : a=p
    · subst a
      rw [hcBackPath_at_pivot] at hx hy
      exact Option.some.inj (hx.symm.trans hy)
    cases k with
    | zero => simp [hcBackPath,hp] at hy
    | succ k =>
      rw [hcBackPath_succ,if_neg hp] at hx hy
      cases hn : hcBackNext s t p a with
      | none => simp [hn] at hx
      | some b =>
        simp only [hn,Option.bind_some] at hx hy
        exact hcMapCons_unique hx hy (fun u v => ih k b u v)

/-- Dropping the initial vertex of a successful, nonsingleton scan leaves
another actual scan of the same grid, with one less unit of fuel. -/
theorem hcBackPath_tail_run {s : Finset Cell} {t : HCGrid} {p a x y : Cell}
    {k : ℕ} {zs : List Cell} (h : hcBackPath s t p k a = some (x :: y :: zs)) :
    ∃ n, hcBackPath s t p n y = some (y :: zs) := by
  by_cases hp : a=p
  · subst a
    simp [hcBackPath_at_pivot] at h
  cases k with
  | zero => simp [hcBackPath,hp] at h
  | succ n =>
    rw [hcBackPath_succ,if_neg hp] at h
    cases hn : hcBackNext s t p a with
    | none => simp [hn] at h
    | some b =>
      cases hs : hcBackPath s t p n b with
      | none => simp [hn,hs] at h
      | some tail =>
        have eq : a :: tail = x :: y :: zs := by simpa [hn,hs] using h
        have ht := (List.cons.inj eq).2
        obtain ⟨us,hu⟩ := (hcBackPath_trace s t p n b tail hs).head
        have hb : b = y := (List.cons.inj (hu.symm.trans ht)).1
        subst b
        exact ⟨n,hs.trans (congrArg some ht)⟩

theorem hcBackPath_suffix_run {s : Finset Cell} {t : HCGrid} {p a z : Cell}
    {k : ℕ} (before after : List Cell)
    (h : hcBackPath s t p k a = some (before ++ z :: after)) :
    ∃ n, hcBackPath s t p n z = some (z::after) := by
  induction before generalizing a k with
  | nil =>
    obtain ⟨xs,he⟩ := (hcBackPath_trace s t p k a _ h).head
    have hz : z=a := (List.cons.inj he).1
    subst a
    exact ⟨k,h⟩
  | cons c before ih =>
    cases before with
    | nil => exact hcBackPath_tail_run h
    | cons b tail =>
      obtain ⟨n,hb⟩ := hcBackPath_tail_run h
      exact ih hb

/-- At every meeting vertex two actual inverse paths to a given pivot have
the same remaining vertices, in order. -/
theorem hcBackPath_coalesce {s : Finset Cell} {t : HCGrid} {p a b z : Cell}
    {k l : ℕ} {as bs cs ds : List Cell}
    (h₁ : hcBackPath s t p k a = some (as ++ z :: cs))
    (h₂ : hcBackPath s t p l b = some (bs ++ z :: ds)) : cs=ds := by
  obtain ⟨k',ha⟩ := hcBackPath_suffix_run as cs h₁
  obtain ⟨l',hb⟩ := hcBackPath_suffix_run bs ds h₂
  exact (List.cons.inj (hcBackPath_unique s t p k' l' z _ _ ha hb)).2

end TableauFleet
