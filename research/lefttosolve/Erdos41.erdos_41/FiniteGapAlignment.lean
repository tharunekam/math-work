module
prelude
public import LocalGapIntervals
public import GapReconstruction

@[expose] public section
namespace Erdos41.FiniteGapAlignment
open LocalGapIntervals

private theorem arc {P : Nat → Prop} {x y : Nat} (hx : P x) (hy : P y)
    (lt : x<y) : Gap P (y-x) := ⟨x,y,hx,hy,lt,by omega⟩

private theorem relative {P Q : Nat → Prop}
    (incl : ∀ h, Gap P h → Gap Q h) {anchor x y X Y : Nat}
    (qa : Q anchor) (px : P x) (py : P y)
    (orientation : X+y=Y+x ∨ X+x=Y+y) : GapReconstruction.Represents Q X Y := by
  by_cases same : x=y
  · exact ⟨anchor,anchor,qa,qa,by omega⟩
  by_cases small : x<y
  · obtain ⟨c,d,hc,hd,_,eq⟩ := incl _ (arc px py small)
    rcases orientation with _|_
    · exact ⟨c,d,hc,hd,by omega⟩
    · exact ⟨d,c,hd,hc,by omega⟩
  · obtain ⟨c,d,hc,hd,_,eq⟩ := incl _ (arc py px (by omega))
    rcases orientation with _|_
    · exact ⟨d,c,hd,hc,by omega⟩
    · exact ⟨c,d,hc,hd,by omega⟩

private theorem fill {P Q : Nat → Prop} (uniq : ListTripleBridge.Unique Q)
    (F : Nat → Nat) (transfer : ∀ {x y}, P x → P y → GapReconstruction.Represents Q (F x) (F y))
    {p s t : Nat} (pp : P p) (ps : P s) (pt : P t)
    (qp : Q (F p)) (qs : Q (F s)) (qt : Q (F t))
    (diff₁ : F p≠F s) (diff₂ : F p≠F t) (diff₃ : F s≠F t) :
    ∀ x, P x → Q (F x) := by
  intro x hx
  exact GapReconstruction.three_anchors uniq qp qs qt diff₁ diff₂ diff₃
    (transfer hx pp) (transfer hx ps) (transfer hx pt)

/-- A bounded arbitrary source row with endpoints zero and T embeds wholly
under one of the two endpoint alignments whenever all its gaps occur in a
B₃ target. The target may be infinite. -/
theorem align {P Q : Nat → Prop} (uniq : ListTripleBridge.Unique Q)
    (incl : ∀ h, Gap P h → Gap Q h)
    {p T b : Nat} (p0 : P 0) (pp : P p) (pT : P T)
    (positive : 0<p) (interior : p<T) (bounded : ∀ x, P x → x≤T)
    (base : Q b) (top : Q (b+T)) :
    (∀ x, P x → Q (b+x)) ∨ (∀ x, P x → Q (b+(T-x))) := by
  have forward {x y : Nat} (hx : P x) (hy : P y) :
      GapReconstruction.Represents Q (b+x) (b+y) :=
    relative incl base hx hy (Or.inl (by omega))
  have backward {x y : Nat} (hx : P x) (hy : P y) :
      GapReconstruction.Represents Q (b+(T-x)) (b+(T-y)) := by
    have bx := bounded x hx
    have sy := bounded y hy
    exact relative incl base hx hy (Or.inr (by omega))
  have zero : Q (b+0) := by simpa using base
  have choice := GapReconstruction.two_anchors uniq zero top (by omega)
    (forward pp p0) (forward pp pT)
  rcases choice with yes|⟨z,qz,hz⟩
  · exact Or.inl (fill uniq (fun x => b+x) forward p0 pp pT zero yes top
      (by omega) (by omega) (by omega))
  · have eq : z=b+(T-p) := by omega
    have qmid : Q (b+(T-p)) := eq ▸ qz
    have lo : Q (b+(T-0)) := by simpa using top
    have hi : Q (b+(T-T)) := by simpa using base
    exact Or.inr (fill uniq (fun x => b+(T-x)) backward p0 pp pT lo qmid hi
      (by omega) (by omega) (by omega))

end Erdos41.FiniteGapAlignment
#print axioms Erdos41.FiniteGapAlignment.align
