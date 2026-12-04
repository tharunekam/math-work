import W19JoinedMarks
import W19NestFirstLayouts
import W19NestFirstTrace

/-!
Concatenate exact two-reader owner certificates at a genuinely shared
terminal/initial move. The prior contribution to the seam gap is retained;
the next certificate's conventional initial zero is omitted.
-/

namespace W19JoinedOwners

open W19ClockTraps W19EventModel W19GapTree W19NestFirstGeometry W19NestFirstTrace
  W19NestFirstLayouts W19JoinedMarks

variable {m n k l : ℕ}

def stitch (L : Fin (m+1) → Event) (R : Fin (n+1) → Event) : Fin (m+n+1) → Event :=
  Fin.addCases (m:=m) (n:=n+1) (fun i : Fin m => L i.castSucc)
    (Fin.cases (L (Fin.last m)) (fun i => R i.succ))

theorem stitch_zero_right (L : Fin (m+1) → Event) (R : Fin (n+1) → Event) :
    stitch L R (rightLeaf m 0) = L (Fin.last m) := by
  change stitch L R ((0 : Fin (n+1)).natAdd m) = _
  simp only [stitch,Fin.addCases_right,Fin.cases_zero]

theorem stitch_right_succ (L : Fin (m+1) → Event) (R : Fin (n+1) → Event) (i : Fin n) :
    stitch L R (rightLeaf m i.succ) = R i.succ := by
  change stitch L R (i.succ.natAdd m) = _
  simp only [stitch,Fin.addCases_right,Fin.cases_succ]

theorem stitch_left (L : Fin (m+1) → Event) (R : Fin (n+1) → Event) (i : Fin (m+1)) :
    stitch L R (leftLeaf n i) = L i := by
  refine Fin.lastCases ?_ (fun a => ?_) i
  · rw [seam,stitch_zero_right]
  · change stitch L R (a.castAdd (n+1)) = _
    simp only [stitch,Fin.addCases_left]

theorem stitch_list (L : Fin (m+1) → Event) (R : Fin (n+1) → Event) :
    List.ofFn (stitch L R) = List.ofFn L ++ List.ofFn (fun a : Fin n => R a.succ) := by
  have hb : before (m:=m) (n:=n) (stitch L R) = fun a : Fin m => L a.castSucc :=
    funext (fun a => stitch_left L R a.castSucc)
  have ha : after (m:=m) (n:=n) (stitch L R) = fun a : Fin n => R a.succ :=
    funext (stitch_right_succ L R)
  rw [ofFn_seam (stitch L R),hb,ha,
    show middle (m:=m) (n:=n) (stitch L R) = _ from stitch_zero_right L R,
    ← List.ofFn_succ_last (f:=L)]

theorem joined_selection (L : Fin (m+1) → Event) (R : Fin (n+1) → Event)
    (side : Bool) (e : Fin (k+1) ↪o Fin (m+1)) (f : Fin (l+1) ↪o Fin (n+1))
    (he : e (Fin.last k)=Fin.last m) (hf : f 0=0)
    (hL : ∀ j, (∃ a,e a=j) ↔ selected side (L j)=true)
    (hR : ∀ j, (∃ b,f b=j) ↔ selected side (R j)=true)
    (hmove : (L (Fin.last m)).move=(R 0).move) (j : Fin (m+n+1)) :
    (∃ i,joined e f he hf i=j) ↔ selected side (stitch L R j)=true := by
  refine Fin.addCases (m:=m) (n:=n+1) (fun a => ?_) (fun b => ?_) j
  · change (∃ i,joined e f he hf i=leftLeaf n a.castSucc) ↔
      selected side (stitch L R (leftLeaf n a.castSucc))=true
    rw [range_left,stitch_left]
    exact hL _
  · change (∃ i,joined e f he hf i=rightLeaf m b) ↔ selected side (stitch L R (rightLeaf m b))=true
    rw [range_right,hR b]
    refine Fin.cases ?_ (fun z => ?_) b
    · rw [stitch_zero_right]
      simp only [selected,hmove]
    · rw [stitch_right_succ]

theorem mark_start {first : Event} {rest : List Event} {side : Bool} {k : ℕ}
    (p : MarkedSubsequence first rest side k) (h : selected side first=true) : p.index 0=0 := by
  obtain ⟨i,hi⟩ := (p.range_iff 0).mpr h
  exact le_antisymm (hi ▸ p.index.monotone (Fin.zero_le i)) (Fin.zero_le _)

theorem mark_end {first : Event} {rest : List Event} {side : Bool} {k : ℕ}
    (p : MarkedSubsequence first rest side k)
    (h : selected side (traceAt first rest (Fin.last rest.length))=true) :
    p.index (Fin.last k)=Fin.last rest.length := by
  obtain ⟨i,hi⟩ := (p.range_iff _).mpr h
  exact le_antisymm (Fin.le_last _) (hi ▸ p.index.monotone (Fin.le_last i))

def joinOwner {K k₀ k₁ l₀ l₁ : ℕ} {o : Owner} {u v w : List Event}
    {x : Fin k₀ → ℕ} {y : Fin k₁ → ℕ} {s : Fin l₀ → ℕ} {t : Fin l₁ → ℕ}
    (c : OwnerCertificate K o u k₀ k₁ x y) (d : OwnerCertificate K o v l₀ l₁ s t)
    (htrace : ownerTrace o w = c.first :: (c.rest ++ d.rest))
    (hl : (traceAt c.first c.rest (Fin.last c.rest.length)).move=⟨o,true,true⟩)
    (hr : d.first.move=⟨o,true,true⟩) :
    OwnerCertificate K o w (k₀+l₀) (k₁+l₁) (joinGaps x s) (joinGaps y t) := by
  let L := traceAt c.first c.rest
  let R := traceAt d.first d.rest
  let g := traceGaps c.rest
  let h := traceGaps d.rest
  have hf₀ := mark_end c.firstMarks (by simp [selected,hl])
  have hf₁ := mark_end c.secondMarks (by simp [selected,hl])
  have hs₀ := mark_start d.firstMarks (by simp [selected,hr])
  have hs₁ := mark_start d.secondMarks (by simp [selected,hr])
  have hm : (L (Fin.last c.rest.length)).move=(R 0).move := hl.trans hr.symm
  apply W19NestFirstIndexed.ofIndexed (stitch L R) (joinGaps g h) _ _ _
    (bounds_join g h c.gap_bounds d.gap_bounds)
    (joined _ _ hf₀ hs₀) (joined _ _ hf₁ hs₁)
    (joined_selection L R false _ _ hf₀ hs₀ c.firstMarks.range_iff d.firstMarks.range_iff hm)
    (joined_selection L R true _ _ hf₁ hs₁ c.secondMarks.range_iff d.secondMarks.range_iff hm)
    _ _ (adjacent _ _ hf₀ hs₀ g h x s c.first_profile d.first_profile)
    (adjacent _ _ hf₁ hs₁ g h y t c.second_profile d.second_profile)
  · rw [stitch_list]
    have hL : List.ofFn L=c.first :: c.rest := List.ofFn_getElem (xs:=c.first::c.rest)
    have hR : List.ofFn (fun i : Fin d.rest.length => R i.succ)=d.rest := List.ofFn_getElem (xs:=d.rest)
    rw [hL,hR]
    exact htrace
  · change (stitch L R (leftLeaf d.rest.length 0)).gap=0
    rw [stitch_left]
    exact c.first_gap
  · intro a
    refine Fin.addCases (m:=c.rest.length) (n:=d.rest.length) (fun i => ?_) (fun j => ?_) a
    · change (stitch L R (leftLeaf d.rest.length i.succ)).gap=_
      rw [stitch_left]
      simp only [joinGaps,Fin.addCases_left]
      rfl
    · change (stitch L R (rightLeaf c.rest.length j.succ)).gap=_
      rw [stitch_right_succ]
      simp only [joinGaps,Fin.addCases_right]
      rfl

def reindex {K k₀ k₁ k₀' k₁' : ℕ} {o : Owner} {w : List Event}
    {x : Fin k₀ → ℕ} {y : Fin k₁ → ℕ} {x' : Fin k₀' → ℕ} {y' : Fin k₁' → ℕ}
    (c : OwnerCertificate K o w k₀ k₁ x y)
    (h₀ : k₀=k₀') (h₁ : k₁=k₁') (hx : ∀ i,x i=x' (Fin.cast h₀ i))
    (hy : ∀ i,y i=y' (Fin.cast h₁ i)) : OwnerCertificate K o w k₀' k₁' x' y' := by
  subst k₀' k₁'
  have hx' : x=x' := funext hx
  have hy' : y=y' := funext hy
  simpa only [hx',hy'] using c

end W19JoinedOwners
