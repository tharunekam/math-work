import ReverseBeyondEndpoint
import ReverseHistory

namespace TableauFleet

/-- With the left boundary at the starting column the only possible
backward moves are vertical, so every lower cell reaches the pivot. -/
theorem hcBackPath_sameColumn (μ : YoungDiagram) (t : HCGrid) (p b : Cell)
    (hb : b ∈ μ) (hc : b.2=p.2) (hr : p.1 ≤ b.1) :
    ∃ path, hcBackPath μ.cells t p (μ.cells.card+1) b=some path := by
  have wall : HCBackBarrier μ t p p.2 (fun _ => p.1) :=
    ⟨fun _ _ _ => le_rfl,rfl,by
      intro z _ lo hi row ne
      exact (ne (Prod.ext row (by omega))).elim⟩
  have bound := hcRank_succ_le_card hb
  obtain ⟨ys,hys,_⟩ := hcBackPath_in_barrier wall (μ.cells.card+1) b hb (by omega)
    (by omega) hr (by omega)
  exact ⟨ys,hys⟩

theorem hcNext_edge {s : Finset Cell} {t : HCGrid} {p c b : Cell}
    (h : hcBackNext s t p c = some b) : c=hcRight b ∨ c=hcDown b := by
  by_cases bad : c.1 < p.1 ∨ c.2 < p.2
  · simp [hcBackNext,bad] at h
  cases dir : hcBackDir s t p c with
  | stop => simp [hcBackNext,bad,dir] at h
  | right =>
    have he : (c.1,c.2-1)=b := by simpa [hcBackNext,bad,dir] using h
    have step := hcBackDir_left dir
    rw [←he]
    exact Or.inl (Prod.ext rfl (by change c.2=c.2-1+1; omega))
  | down =>
    have he : (c.1-1,c.2)=b := by simpa [hcBackNext,bad,dir] using h
    have step := hcBackDir_up dir
    rw [←he]
    exact Or.inr (Prod.ext (by change c.1=c.1-1+1; omega) rfl)

theorem hcNext_witness {s : Finset Cell} {t : HCGrid} {p c : Cell} {n : ℕ} {ys : List Cell}
    (hy : hcBackPath s t p n c = some ys) (hne : c≠p) :
    ∃ n' b tail, hcBackNext s t p c = some b ∧ hcBackPath s t p n' b = some tail ∧
      ys=c::tail := by
  cases n with
  | zero => simp [hcBackPath,hne] at hy
  | succ n =>
    rw [hcBackPath_succ,if_neg hne] at hy
    cases hn : hcBackNext s t p c with
    | none => simp [hn] at hy
    | some b =>
      cases ht : hcBackPath s t p n b with
      | none => simp [hn,ht] at hy
      | some tail =>
        refine ⟨n,b,tail,rfl,ht,?_⟩
        simpa [hn,ht] using (hy.symm)

theorem hcNext_outside {s : Finset Cell} {t : HCGrid} {p a c : Cell} {xs : List Cell}
    (tr : HCBackTrace p a xs) (col : a.2 < c.2) (row : a.1 < c.1) :
    hcBackNext s (hcUndoPath xs t) (hcDown p) c = hcBackNext s t p c := by
  have bounds := tr.pivot_le
  have left : (c.1,c.2-1) ∉ xs := by
    intro hm
    have h := (tr.le_start _ hm).1
    change c.1 ≤ a.1 at h
    omega
  have up : (c.1-1,c.2) ∉ xs := by
    intro hm
    have h := (tr.le_start _ hm).2
    change c.2 ≤ a.2 at h
    omega
  have old : ¬ (c.1 < p.1 ∨ c.2 < p.2) := by omega
  have new : ¬ (c.1 < (hcDown p).1 ∨ c.2 < (hcDown p).2) := by
    change ¬ (c.1 < p.1+1 ∨ c.2<p.2)
    omega
  unfold hcBackNext
  rw [if_neg new, if_neg old]
  simp only [hcBackDir,hcRead,hcDown,
    hcUndoPath_off _ _ _ left,hcUndoPath_off _ _ _ up]

/-- Outside the preceding path's last column, the comparison neighbors
are untouched by its slide. Follow the old trace to the first column
inside the barrier, then switch to the barrier totality theorem. -/
private theorem hcFollowLowerBackward {μ : YoungDiagram} {t : HCGrid} {p a : Cell} {xs : List Cell}
    {f : ℕ → ℕ} (tr : HCBackTrace p a xs) (selected_floor : HCAboveFloor f xs)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j))
    (fuel : ℕ) (c : Cell) {k : ℕ} {ys : List Cell} (hy : hcBackPath μ.cells t p k c = some ys)
    (hc : c ∈ μ) (lower : a.1 < c.1)
    (outside : ∀ z ∈ ys, a.2 < z.2 → a.1 < z.1) (prior : HCAboveFloor f ys)
    (room : hcRank c ≤ fuel) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) fuel c = some path ∧
      HCAboveFloor (hcAdvanceFloor f p xs) path := by
  induction fuel generalizing c k ys with
  | zero =>
    change c.1+c.2 ≤ 0 at room
    omega
  | succ n ih =>
    have pb := tr.pivot_le
    have pc := (hcBackPath_trace _ _ _ _ _ _ hy).pivot_le
    by_cases inside : c.2 ≤ a.2
    · have last := (hcColumnFloor_cuts tr).2.1 (a.2+1) (Nat.lt_succ_self _)
      have mono := hcColumnFloor_mono p xs (show c.2 ≤ a.2+1 by omega)
      obtain ⟨path,hpath,wall⟩ := hcBackPath_in_barrier (hcBarrier_after_path tr t strict)
        (n+1) c hc pc.2 inside (by omega) room
      refine ⟨path,hpath,?_⟩
      intro z hz
      obtain ⟨_,lo,hi,row⟩ := wall z hz
      exact hcAdvance_inside tr selected_floor lo hi row
    have east : a.2 < c.2 := by omega
    have oldne : c≠p := by intro e; have h := congrArg Prod.snd e; omega
    have newne : c≠hcDown p := by
      intro e
      have h := congrArg Prod.snd e
      change c.2=p.2 at h
      omega
    obtain ⟨k',b,tail,move,next,he⟩ := hcNext_witness hy oldne
    have edge := hcNext_edge move
    have inShape : b ∈ μ := by
      rcases edge with rfl | rfl
      · exact μ.up_left_mem le_rfl (Nat.le_succ _) hc
      · exact μ.up_left_mem (Nat.le_succ _) le_rfl hc
    have below : ∀ z ∈ tail, a.2 < z.2 → a.1 < z.1 :=
      fun z hz => outside z (by simpa only [he] using List.mem_cons_of_mem c hz)
    have lb : a.1 < b.1 := by
      by_cases hb : a.2 < b.2
      · have hhead : b ∈ tail := by
          obtain ⟨us,hu⟩ := (hcBackPath_trace _ _ _ _ _ _ next).head
          simp [hu]
        exact below b hhead hb
      · rcases edge with e | e
        · simpa [e,hcRight] using lower
        · have h := congrArg Prod.snd e
          change c.2=b.2 at h
          omega
    have rnew : hcRank b ≤ n := by
      change c.1+c.2 ≤ n+1 at room
      rcases edge with e | e <;> simp [e,hcRight,hcDown] at room <;> unfold hcRank <;> omega
    have past : HCAboveFloor f tail := fun z hz => prior z (by rw [he]; exact List.mem_cons_of_mem c hz)
    obtain ⟨out,done,safe⟩ := ih b next inShape lb below past rnew
    refine ⟨c::out,?_,?_⟩
    · rw [hcBackPath_succ,if_neg newne,hcNext_outside tr east lower,move]
      simp [done]
    · intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst z
        have old := prior c (by rw [he]; exact List.mem_cons_self)
        have last := (hcColumnFloor_cuts tr).2.1 c.2 east
        unfold hcAdvanceFloor
        exact max_le old (by omega)
      · exact safe z hz

/-- Every unchanged candidate strictly below the selected endpoint reaches
the next pivot, even when its original column exceeds the entire former
path's column range. -/
theorem hcUnshiftedCandidate_history {μ : YoungDiagram} {t : HCGrid} {p a b : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hy : hcBackPath μ.cells t p k b = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : a.1 < b.1)
    (hb : b ∈ μ) {f : ℕ → ℕ} (selected_floor : HCAboveFloor f xs) (old : HCAboveFloor f ys)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j)) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1) b = some path ∧
      HCAboveFloor (hcAdvanceFloor f p xs) path := by
  have bound := hcRank_succ_le_card hb
  exact hcFollowLowerBackward (hcBackPath_trace _ _ _ _ _ _ hx) selected_floor strict (μ.cells.card+1) b
    hy hb height (fun _ hz hcol => hcOther_beyond_endpoint hx hy order hz hcol) old (by omega)

theorem hcUnshiftedCandidate_reaches {μ : YoungDiagram} {t : HCGrid} {p a b : Cell} {n k : ℕ}
    {xs ys : List Cell} (hx : hcBackPath μ.cells t p n a = some xs)
    (hy : hcBackPath μ.cells t p k b = some ys)
    (order : compare (hcPathKey xs) (hcPathKey ys) ≠ .gt) (height : a.1 < b.1)
    (hb : b ∈ μ)
    (strict : ∀ i j, HCWestIn i j xs → (i+1,j) ∈ μ → t (i,j) < t (i+1,j)) :
    ∃ path, hcBackPath μ.cells (hcUndoPath xs t) (hcDown p) (μ.cells.card+1) b = some path := by
  obtain ⟨out,done,_⟩ := hcUnshiftedCandidate_history hx hy order height hb (f := fun _ => 0)
    (fun z _ => Nat.zero_le z.1) (fun z _ => Nat.zero_le z.1) strict
  exact ⟨out,done⟩

end TableauFleet
