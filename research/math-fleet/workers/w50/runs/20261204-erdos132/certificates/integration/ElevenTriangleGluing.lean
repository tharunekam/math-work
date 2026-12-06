import ElevenTriangleCards
import GramConnector

namespace Erdos132.ElevenTriangleGluing

open Finset Erdos132.PlanarGram Erdos132.PatternRestriction Erdos132.ElevenTriangleCards
open scoped Classical

/-- Replacing the ninth site cannot change the missing spoke colour at an
old site if all four degrees agree and every old-to-old edge is fixed. -/
theorem spoke_eq (d e : Table) (x z : V) (xz : x≠z)
    (common : ∀ y, y≠x → y≠z → label d x y = label e x y)
    (same : ∀ c, degree d x c=degree e x c) : label d x z=label e x z := by
  classical
  let c := label d x z
  let F := univ.filter (fun y : V => y≠x ∧ label d x y=c)
  let G := univ.filter (fun y : V => y≠x ∧ label e x y=c)
  have counts := same c
  simp only [degree,Fintype.card_subtype] at counts
  change F.card = G.card at counts
  have zF : z∈F := mem_filter.mpr ⟨mem_univ _,xz.symm,rfl⟩
  by_contra diff
  have zG : z∉G := fun h => diff (mem_filter.mp h).2.2.symm
  have erase : F.erase z = G.erase z := by
    ext y
    by_cases yz : y=z
    · simp [yz]
    by_cases yx : y=x
    · simp [F,G,yx]
    · simp [F,G,yz,yx,common y yx yz]
  have eq := congrArg Finset.card erase
  rw [card_erase_of_mem zF,erase_eq_of_notMem zG] at eq
  have pos := card_pos.mpr (show F.Nonempty from ⟨z,zF⟩)
  omega

def slot (i : Fin 3) (x : V) : Fin 8 ⊕ Fin 3 :=
  Fin.lastCases (Sum.inr i) Sum.inl x

private theorem slot_inj (i : Fin 3) : Function.Injective (slot i) := by
  exact (by decide : ∀ (j : Fin 3) (x y : V), slot j x=slot j y → x=y) i

private theorem old_slot : ∀ (i : Fin 3) (x : V), x≠Fin.last 8 → slot i x=slot 0 x := by decide

/-- Eight common sites and three further sites cannot have all the old
edges and all three stars drawn from four popular lengths. The three
remaining edges may have arbitrary lengths. -/
theorem impossible (p : Fin 8 ⊕ Fin 3 → Plane) (inj : Function.Injective p)
    (d : Fin 3 → Table) (r : C → ℝ) (rinj : Function.Injective r)
    (metric : ∀ i x y, x≠y →
      sqDist (p (slot i x)) (p (slot i y)) = r (label (d i) x y))
    (popular : ∀ c, 12 ≤ internalCount (d 0) (Fin.last 8) c +
      degree (d 0) (Fin.last 8) c + degree (d 1) (Fin.last 8) c +
      degree (d 2) (Fin.last 8) c) : False := by
  classical
  let z := Fin.last 8
  have real (i : Fin 3) : Realizable (d i) := by
    refine ⟨fun x => p (slot i x),r,inj.comp (slot_inj i),rinj,?_⟩
    intro x y xy
    simpa only [label,min_eq_left xy.le,max_eq_right xy.le] using metric i x y xy.ne
  have common (i : Fin 3) (x y : V) (ne : x≠y) (xz : x≠z) (yz : y≠z) :
      label (d i) x y=label (d 0) x y := by
    apply rinj
    rw [←metric i x y ne,←metric 0 x y ne,old_slot i x xz,old_slot i y yz]
  have counts (i : Fin 3) (c : C) : internalCount (d i) z c=internalCount (d 0) z c := by
    apply congrArg (fun n : ℕ => n/2)
    apply Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl (V×V)) ?_)
    rintro ⟨x,y⟩
    change (x≠y ∧ x≠z ∧ y≠z ∧ label (d i) x y=c) ↔
      (x≠y ∧ x≠z ∧ y≠z ∧ label (d 0) x y=c)
    constructor
    · rintro ⟨ne,xz,yz,ed⟩
      exact ⟨ne,xz,yz,(common i x y ne xz yz).symm.trans ed⟩
    · rintro ⟨ne,xz,yz,ed⟩
      exact ⟨ne,xz,yz,(common i x y ne xz yz).trans ed⟩
  have reg := three_regular d real z counts popular
  have fixed (a : Fin 8) (i : Fin 3) : sqDist (p (.inl a)) (p (.inr i)) =
      r (label (d 0) a.castSucc z) := by
    have az : a.castSucc≠z := a.castSucc_lt_last.ne
    have same := spoke_eq (d i) (d 0) a.castSucc z az
      (fun y yx yz => common i _ y yx.symm az yz)
      (fun c => (reg i _ c).trans (reg 0 _ c).symm)
    have eq := (metric i a.castSucc z az).trans (congrArg r same)
    simpa [slot,z] using eq
  exact not_three_common p inj (a:=.inl 0) (b:=.inl 1) (c:=.inr 0) (d:=.inr 1) (e:=.inr 2)
    (by decide) (by decide) (by decide) (by decide)
    (fixed 0 0) (fixed 0 1) (fixed 0 2) (fixed 1 0) (fixed 1 1) (fixed 1 2)

end Erdos132.ElevenTriangleGluing

#print axioms Erdos132.ElevenTriangleGluing.spoke_eq
#print axioms Erdos132.ElevenTriangleGluing.impossible
