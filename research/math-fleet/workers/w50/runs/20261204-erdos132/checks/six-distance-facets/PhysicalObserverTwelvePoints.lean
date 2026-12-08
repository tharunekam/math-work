import PhysicalObserverModelClosure

namespace Erdos132.ObserverPatterns
open Erdos132.RoundedInterval
open Erdos132.ObserverInterval (stride Represents)
open Erdos132.ObserverCharts (Point dist2)

def among (p : Nat → Point) (q : Fin 5 → Point) (x : Point) : Prop :=
  (∃ i : Fin 7,p i.val=x) ∨ ∃ i : Fin 5,q i=x

private theorem pair_member (i j : Nat) (hi : i<7) (hj : j<7) (order : i<j) : (i,j)∈pairs := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hj,decide_eq_true order⟩

private theorem all_old_active (M : Model) (green : seedCharts M=true) (c : Nat) (hc : c<5) :
    ∃ e∈pairs,pairHue M e=c := by
  have g:=green
  simp only [seedCharts,Bool.and_eq_true_iff] at g
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,old⟩,_⟩,_⟩,_⟩,_⟩:=g
  have real:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp old c (List.mem_range.mpr hc))).1
  let matches:=pairs.filter (fun e=>pairHue M e==c)
  cases he : matches with
  | nil =>
    change (allBounds (matches.map (pairRadius M))).ok=true at real
    simp [he,allBounds] at real
  | cons e es =>
    have h : e∈matches := by rw [he]; exact .head _
    obtain ⟨inP,col⟩:=List.mem_filter.mp h
    exact ⟨e,inP,by simpa using col⟩

/-- Geometric closure for a registered five-old-hue seven-anchor rectangle.
The assumptions specify the twelve actual plane points, their labels, the
attained global diameter and the cap on the actual 66 unordered pairs. -/
theorem excludes_twelve_points (M : Model) (es : List Entry) (cert : ObserverDiameter.Witness)
    (seeds : seedCharts M=true) (rows : rowCoverage M (es.map Entry.word)=true)
    (graph : noCappedFive M es=true) (diam : ObserverDiameter.checked M cert=true)
    (p : Nat → Point) (q : Fin 5 → Point) (r : Nat → ℝ)
    (spokes : Fin 5 → Nat → Nat) (mutual : Fin 5 → Fin 5 → Nat) (unique : Function.Injective q)
    (coordinate : ∀ i,i<7 → Represents stride (site M i) (p i))
    (core : ∀ e∈pairs,dist2 (p e.1) (p e.2)=r (pairHue M e))
    (colors : ∀ j i,i<7 → spokes j i<6) (seen : ∀ j i,i<7 → dist2 (q j) (p i)=r (spokes j i))
    (opposite : ∀ a b,mutual a b=mutual b a)
    (pairsMeasured : ∀ a b,a≠b → mutual a b<6 ∧ dist2 (q a) (q b)=r (mutual a b))
    (maximum : ∀ x y,among p q x → among p q y → dist2 x y≤r 5)
    (attain : ∃ x y,among p q x ∧ among p q y ∧ dist2 x y=r 5)
    (cap : ∀ c,c<6 → (pairs.map (pairHue M) ++
       arrangementLabels (fun j=>vertices.map (spokes j)) mutual (List.finRange 5) []).count c≤15) : False := by
  have g:=seeds
  simp only [seedCharts,Bool.and_eq_true_iff] at g
  obtain ⟨⟨⟨⟨⟨⟨_,pOK⟩,_⟩,_⟩,_⟩,_⟩,_⟩:=g
  have oldColor (e : Nat × Nat) (h : e∈pairs) : pairHue M e<5 :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp pOK e h)).2
  have isAnchor (i : Nat) (hi : i<7) : among p q (p i) := Or.inl ⟨⟨i,hi⟩,rfl⟩
  have oldRanges:=palette_actual M seeds p r coordinate core
  have dom (c : Nat) (hc : c<5) : r c≤r 5 := by
    obtain ⟨e,mem,label⟩:=all_old_active M seeds c hc
    obtain ⟨i,j⟩:=pair_limits e mem
    rw [←label,←core e mem]
    exact maximum _ _ (isAnchor _ i) (isAnchor _ j)
  have paletteCore (i j : Nat) (hi : i<7) (hj : j<7) : oldOrZero r (dist2 (p i) (p j)) := by
    rcases lt_trichotomy i j with lt|eq|gt
    · have mem:=pair_member i j hi hj lt
      exact Or.inr ⟨_,oldColor _ mem,core _ mem⟩
    · subst j
      exact Or.inl (by simp [dist2])
    · have mem:=pair_member j i hj hi gt
      have rev : dist2 (p i) (p j)=dist2 (p j) (p i) := by unfold dist2; ring
      exact Or.inr ⟨_,oldColor _ mem,rev.trans (core _ mem)⟩
  have touching (x : Point) (hx : among p q x) (i : Nat) (hi : i<7) :
      oldOrZero r (dist2 x (p i)) ∨ dist2 x (p i)=r 5 := by
    rcases hx with ⟨j,h⟩|⟨j,h⟩
    · rw [←h]
      exact Or.inl (paletteCore j.val i j.isLt hi)
    · rw [←h,seen j i hi]
      by_cases eq:spokes j i=5
      · exact Or.inr (congrArg r eq)
      · exact Or.inl (Or.inr ⟨_,by have u:=colors j i hi; omega,rfl⟩)
  obtain ⟨x,y,hx,hy,ends⟩:=attain
  have outer:=physical_outer_radius M cert diam p r x y (r 5) ends coordinate oldRanges dom paletteCore
    (touching x hx) (touching y hy)
  apply excludes_five_actual M es seeds rows graph p q r spokes mutual unique coordinate _ colors
    seen opposite pairsMeasured cap
  intro k hk
  by_cases old : k<5
  · rw [frame_radius_old M k old]
    exact oldRanges k old
  · have eq:k=5 := by omega
    simpa only [eq,frame_radius_diameter] using outer

/-- The original geometric cap is impossible for an explicit five-hue core
box, with all 66 measured pair colors counted on the twelve actual points. -/
def NoCappedTwelve (M : Model) : Prop :=
  ∀ (p : Nat → Point) (q : Fin 5 → Point) (r : Nat → ℝ)
    (spokes : Fin 5 → Nat → Nat) (mutual : Fin 5 → Fin 5 → Nat) (unique : Function.Injective q)
    (coordinate : ∀ i,i<7 → Represents stride (site M i) (p i))
    (core : ∀ e∈pairs,dist2 (p e.1) (p e.2)=r (pairHue M e))
    (colors : ∀ j i,i<7 → spokes j i<6) (seen : ∀ j i,i<7 → dist2 (q j) (p i)=r (spokes j i))
    (opposite : ∀ a b,mutual a b=mutual b a)
    (pairsMeasured : ∀ a b,a≠b → mutual a b<6 ∧ dist2 (q a) (q b)=r (mutual a b))
    (maximum : ∀ x y,among p q x → among p q y → dist2 x y≤r 5)
    (attain : ∃ x y,among p q x ∧ among p q y ∧ dist2 x y=r 5)
    (cap : ∀ c,c<6 → (pairs.map (pairHue M) ++
       arrangementLabels (fun j=>vertices.map (spokes j)) mutual (List.finRange 5) []).count c≤15), False

theorem noCappedTwelve_of_checked (M : Model) (es : List Entry) (cert : ObserverDiameter.Witness)
    (seeds : seedCharts M=true) (rows : rowCoverage M (es.map Entry.word)=true)
    (graph : noCappedFive M es=true) (diam : ObserverDiameter.checked M cert=true) : NoCappedTwelve M :=
  excludes_twelve_points M es cert seeds rows graph diam

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.excludes_twelve_points
#print axioms Erdos132.ObserverPatterns.noCappedTwelve_of_checked
