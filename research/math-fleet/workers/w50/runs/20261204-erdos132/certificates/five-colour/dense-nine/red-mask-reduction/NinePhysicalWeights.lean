import NinePhysicalTally
import NineStarHistogram

namespace Erdos132.NinePhysicalWeights

open Erdos132.NinePhysicalTally Erdos132.NineSpokeWeight Erdos132.NineHistogram
open Erdos132.NineExteriorGeometry Erdos132.PatternRestriction Erdos132.FiveColourRejection Erdos132.RedMask

def oldCounts (n code : Nat) : Profile := profile (triangle n (oldSlot n code))
def totals (o x y : Profile) (last : Nat) : Profile := joined (joined (joined o x) y) (profile [last])
def Passing (o x y : Profile) (last : Nat) : Prop :=
  let all := totals o x y last
  10≤all.a ∧ 10≤all.b ∧ 10≤all.c ∧ 0<all.blue ∧ 0<all.red

private theorem singleton_counts (j : Fin 5) :
    (profile [j.val]).a=(unit j.val).a ∧ (profile [j.val]).b=(unit j.val).b ∧
    (profile [j.val]).c=(unit j.val).c ∧
    (profile [j.val]).a=indicator 0 j.val ∧ (profile [j.val]).b=indicator 1 j.val ∧
    (profile [j.val]).c=indicator 2 j.val ∧ (profile [j.val]).blue=indicator 3 j.val ∧
    (profile [j.val]).red=indicator 4 j.val := by
  revert j
  decide +kernel

theorem ordinary_hues (e : Fin 5 ↪ Fin 5) (special : (e 3=3 ∧ e 4=4) ∨ (e 3=4 ∧ e 4=3)) :
    ∀i : Fin 5,i.val<3→(e i).val<3 := by
  intro i lt
  have a : e i≠e 3 := e.injective.ne (fun eq => by rw [eq] at lt; omega)
  have b : e i≠e 4 := e.injective.ne (fun eq => by rw [eq] at lt; omega)
  by_contra! big
  have opt : e i=3 ∨ e i=4 := by
    have choice : (e i).val=3 ∨ (e i).val=4 := by omega
    exact choice.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases special with s|s
  · exact opt.elim (fun h => a (h.trans s.1.symm)) (fun h => b (h.trans s.2.symm))
  · exact opt.elim (fun h => b (h.trans s.2.symm)) (fun h => a (h.trans s.1.symm))

/-- All numerical antecedents of the two exterior-site branches hold for
a real nine-point configuration. Either of the two sites may have the
higher weighted count. -/
theorem choose_physical {code : Nat} {d : Colouring 9 5} (e : Embedding (board 7 code) d)
    (x y : Fin 9) (xf : ∀i,e.site i≠x) (yf : ∀i,e.site i≠y) (xy : x≠y)
    (w : Counts) (ordinary : ∀i : Fin 5,i.val<3 → 10≤pairCount d (e.colour i))
    (rarity : pairCount d (e.colour 3)+pairCount d (e.colour 4)≤6)
    (blue : 0<pairCount d (e.colour 3)) (red : 0<pairCount d (e.colour 4)) :
    let o := oldCounts 7 code
    let l := radialProfile 7 (radial e x)
    let r := radialProfile 7 (radial e y)
    let k := (inverseHue e (label d x y)).val
    Passing o l r k ∧ Passing o r l k ∧
      ((Heavy o l w ∧ MaskHeavy o l w ∧ MaskPartner o l r) ∨
       (Heavy o r w ∧ MaskHeavy o r w ∧ MaskPartner o r l)) := by
  let o := oldCounts 7 code
  let l := radialProfile 7 (radial e x)
  let r := radialProfile 7 (radial e y)
  let k := inverseHue e (label d x y)
  change Passing o l r k.val ∧ Passing o r l k.val ∧ _
  have exact0 : pairCount d (e.colour 0)=o.a+l.a+r.a+indicator 0 k.val := actual_seven_histogram e x y xf yf xy 0
  have exact1 : pairCount d (e.colour 1)=o.b+l.b+r.b+indicator 1 k.val := actual_seven_histogram e x y xf yf xy 1
  have exact2 : pairCount d (e.colour 2)=o.c+l.c+r.c+indicator 2 k.val := actual_seven_histogram e x y xf yf xy 2
  have exact3 : pairCount d (e.colour 3)=o.blue+l.blue+r.blue+indicator 3 k.val := actual_seven_histogram e x y xf yf xy 3
  have exact4 : pairCount d (e.colour 4)=o.red+l.red+r.red+indicator 4 k.val := actual_seven_histogram e x y xf yf xy 4
  have big0 := ordinary 0 (by decide)
  have big1 := ordinary 1 (by decide)
  have big2 := ordinary 2 (by decide)
  obtain ⟨u0,u1,u2,c0,c1,c2,c3,c4⟩ := singleton_counts k
  have pass : Passing o l r k.val := by
    unfold Passing totals joined
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  have flip : Passing o r l k.val := by
    unfold Passing totals joined
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩
  refine ⟨pass,flip,NinePhysicalTally.choose w o l r k.val (radial_mass 7 _) (radial_mass 7 _) ?_ ?_ ?_ ?_⟩ <;> omega

end Erdos132.NinePhysicalWeights
#print axioms Erdos132.NinePhysicalWeights.ordinary_hues
#print axioms Erdos132.NinePhysicalWeights.choose_physical
