/- SPDX-License-Identifier: Apache-2.0
An avoided triangle needs one submaximal Y gap per maximal X occurrence
and one additional such gap per run of consecutive maximal X gaps.
-/
import W19MaximumBarrier
namespace W19MaximumRuns
open W19AlignedPhysicalTrees W19GapSchedule W19ExactChoices W19ExactWord
abbrev Link := Height × Height

def maximumCount (h : Height) (X : List Height) := X.countP (fun x => decide (val x=val h))
def lowerCount (h : Height) (Y : List Height) := Y.countP (fun y => decide (val y<val h))

def rises (h : Height) (x : Height) : List Link → ℕ
  | [] => 0
  | (_,z)::ls => (if val x≠val h ∧ val z=val h then 1 else 0)+rises h z ls

private theorem budget (g : Family) (h : Height) (ls : List Link) (P Q : List Height) (x : Height)
    (align : P.length=Q.length) (big : ∀ a∈P++x::ls.map Prod.snd,val a≤val h)
    (hl : g.leftRecord=architectRecord (true,(P++x::ls.map Prod.snd).map val))
    (hr : g.rightRecord=architectRecord (true,(Q++ls.map Prod.fst).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) (avoid : ¬ExactTriangle g) :
    maximumCount h (x::ls.map Prod.snd)+rises h x ls≤lowerCount h (ls.map Prod.fst) := by
  induction ls generalizing P Q x with
  | nil =>
    have ne : val x≠val h := by
      intro eq
      apply avoid
      exact W19LastHostTriangle.triangle g P x Q align.symm
        (fun t ht => by rw [eq];exact big t (List.mem_append_left _ ht))
        (by simpa using hl) (by simpa using hr) floor win
    simp [maximumCount,lowerCount,rises,ne]
  | cons v ls ih =>
    obtain ⟨y,z⟩ := v
    have covered : val x=val h ∨ val z=val h → val y<val h := by
      intro marked
      by_contra! large
      apply avoid
      rcases marked with ex|ez
      · apply W19MiddleHostTriangle.triangle g P Q (z::ls.map Prod.snd) (ls.map Prod.fst) x y
          align.symm (by simp) _ (by omega) hl hr floor win
        intro a ha;rw [ex];exact big a ha
      · apply W19LeftHostTriangle.triangle g (P++[x]) Q (ls.map Prod.snd) (ls.map Prod.fst) z y
          (by simp [align]) (by simp) _ (by omega) (by simpa [List.append_assoc] using hl) hr floor win
        intro a ha;rw [ez];apply big;simpa [List.append_assoc] using ha
    have rest := ih (P++[x]) (Q++[y]) z (by simp [align])
      (by intro t ht;apply big;simpa [List.append_assoc] using ht)
      (by simpa [List.append_assoc] using hl) (by simpa [List.append_assoc] using hr)
    have localCharge : (if val x=val h then 1 else 0)+(if val x≠val h ∧ val z=val h then 1 else 0)
        ≤ if val y<val h then 1 else 0 := by
      by_cases ex : val x=val h
      · simp [ex,covered (Or.inl ex)]
      · by_cases ez : val z=val h
        · simp [ex,ez,covered (Or.inr ez)]
        · simp [ex,ez]
    simp only [maximumCount,lowerCount,List.map_cons,List.countP_cons,decide_eq_true_eq,rises] at rest ⊢
    omega

theorem necessary (g : Family) (h x : Height) (ls : List Link)
    (big : ∀ a∈x::ls.map Prod.snd,val a≤val h)
    (hl : g.leftRecord=architectRecord (true,(x::ls.map Prod.snd).map val))
    (hr : g.rightRecord=architectRecord (true,(ls.map Prod.fst).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) (avoid : ¬ExactTriangle g) :
    val x≠val h ∧ maximumCount h (x::ls.map Prod.snd)+rises h x ls≤lowerCount h (ls.map Prod.fst) := by
  refine ⟨?_,budget g h ls [] [] x rfl big hl hr floor win avoid⟩
  intro eq
  apply avoid
  exact W19FirstHostTriangle.triangle g x _ _ (by simp)
    (fun t ht => by rw [eq];exact big t (List.mem_cons_of_mem _ ht)) hl hr floor win

private theorem riseOccurs (h x : Height) (ls : List Link) (mem : h∈x::ls.map Prod.snd)
    (initial : val x≠val h) : 0<rises h x ls := by
  induction ls generalizing x with
  | nil =>
    have eq : h=x := by simpa using mem
    exact (initial (congrArg val eq.symm)).elim
  | cons e ls ih =>
    obtain ⟨y,z⟩ := e
    have next : h∈z::ls.map Prod.snd := (List.mem_cons.mp mem).resolve_left (fun eq => initial (congrArg val eq.symm))
    by_cases found : val z=val h
    · simp [rises,initial,found];omega
    · have := ih z next found
      simp [rises,found,this]

theorem frequencyTriangle (g : Family) (h x : Height) (ls : List Link) (hasMax : h∈x::ls.map Prod.snd)
    (big : ∀ a∈x::ls.map Prod.snd,val a≤val h)
    (freq : lowerCount h (ls.map Prod.fst)≤maximumCount h (x::ls.map Prod.snd))
    (hl : g.leftRecord=architectRecord (true,(x::ls.map Prod.snd).map val))
    (hr : g.rightRecord=architectRecord (true,(ls.map Prod.fst).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  by_contra no
  obtain ⟨first,budget⟩ := necessary g h x ls big hl hr floor win no
  have positive := riseOccurs h x ls hasMax first
  omega
end W19MaximumRuns
