/- SPDX-License-Identifier: Apache-2.0
A genuine fixed-record winning inside game avoiding a triangle must exhibit
two nondominant endpoint gaps, a strictly isolated peak in the interleaved
gap list, and failure of every one-leaf-deletion explanation.
-/
import W19FirstHostTriangle
import W19LastHostTriangle
import W19NoPeakTriangle
namespace W19NecessaryPeak
open W19PredictedHeader W19GapSchedule W19ExactChoices W19ExactWord W19GapDeletionTriangle
  W19AlignedPhysicalTrees W19NoPeakTriangle

def alternating (x : Height) (ls : List Link) : List Height :=
  x::ls.flatMap (fun yz => [yz.1,yz.2])

def Peak (w : List Height) : Prop := ∃ (p : List Height) (a b c : Height) (s : List Height),
  w=p++a::b::c::s ∧ val a<val b ∧ val c<val b

private theorem longer (u : List Height) {v : List Height} (h : Peak v) : Peak (u++v) := by
  obtain ⟨p,a,b,c,s,e,ab,cb⟩ := h
  exact ⟨u++p,a,b,c,s,by simp [e,List.append_assoc],ab,cb⟩

private theorem spike (prev : Option Height) (x : Height) (ls : List Link)
    (bad : ¬ Compatible prev x ls) : Peak (prev.toList++alternating x ls) := by
  induction ls generalizing prev x with
  | nil => exact (bad trivial).elim
  | cons yz ls ih =>
    obtain ⟨y,z⟩ := yz
    by_cases one : ∀ p∈prev,val x≤max (val p) (val y)
    · by_cases two : val y≤max (val x) (val z)
      · have rest : ¬Compatible (some y) z ls := fun yes => bad ⟨one,two,yes⟩
        have h := longer (prev.toList++[x]) (ih (some y) z rest)
        simpa [alternating,List.append_assoc] using h
      · exact ⟨prev.toList,x,y,z,ls.flatMap (fun yz => [yz.1,yz.2]),by simp [alternating],by omega,by omega⟩
    · obtain ⟨p,hp,violation⟩ := Classical.not_forall.mp one |>.elim
        (fun p h => Exists.intro p (Classical.not_imp.mp h))
      cases prev with
      | none => cases hp
      | some a =>
        have eq : a=p := Option.mem_some_iff.mp hp
        subst p
        exact ⟨[],a,x,y,z::ls.flatMap (fun yz => [yz.1,yz.2]),rfl,by omega,by omega⟩

theorem necessary (g : Family) (x : Height) (links : List Link) (p : List Height) (h : Height)
    (last : x::links.map Prod.snd=p++[h])
    (hl : g.leftRecord=architectRecord (true,(x::links.map Prod.snd).map val))
    (hr : g.rightRecord=architectRecord (true,(links.map Prod.fst).map val))
    (floor : ℕ) (win : W19FamilyReduction.RootWin g.f g.pay floor) (avoid : ¬ ExactTriangle g) :
    (∃ t∈links.map Prod.snd,val x<val t) ∧ (∃ t∈p,val h<val t) ∧
    Peak (alternating x links) ∧ ¬Deletion (x::links.map Prod.snd) (links.map Prod.fst) := by
  have size : p.length=links.length := by have := congrArg List.length last; simpa using this.symm
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! no
    exact avoid (W19FirstHostTriangle.triangle g x _ _ (by simp) no hl hr floor win)
  · by_contra! no
    exact avoid (W19LastHostTriangle.triangle g p h _ (by simp [size]) no (by rwa [←last]) hr floor win)
  · exact spike none x links (fun ok => avoid (W19NoPeakTriangle.triangle g x links ok hl hr floor win))
  · exact fun del => avoid (W19GapDeletionTriangle.anyDeletion g del hl hr floor win)
end W19NecessaryPeak
