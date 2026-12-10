import TwinsWing

/-! # Sorting the matched leaves moves only siblings within each parent
Session sess-20261210-0059-a615. -/
namespace Cage70.Twins
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

abbrev Kids := Bool → Equiv.Perm (Fin 12)
def SortedKids (b : Bool) (R : Inc) (M : Mat) (p : Orders) (q : Kids) : Prop :=
  ∀ s i j u v, Meet b R s u v → slot u = p s i → slot v = p (!s) j →
    q s (wing M s i j) = u

def Positioned (b : Bool) (R : Inc) (M : Mat) : Prop :=
  ∀ s u v, Meet b R s u v ↔
    orient M s (slot u) (slot v) = true ∧
    u = wing M s (slot u) (slot v) ∧ v = wing M (!s) (slot v) (slot u)

variable {b : Bool} {R : Inc} {M : Mat} {p : Orders} {q : Kids}

theorem Ranked.children (rank : Ranked b R M p) (h : ValidInc 35 R) (t : Trees b R)
    (hp0 : b = true → ∀ s, p s 0 = 0) :
    ∃ q : Kids, (∀ s i, slot (q s i) = p s (slot i)) ∧
      (b = true → ∀ s, q s 0 = 0) ∧ SortedKids b R M p q := by
  choose r fix order using rank.order h t
  refine ⟨fun s => liftKids (p s) (r s),?_,?_,?_⟩
  · intro s i
    exact slot_child _ _
  · intro hb s
    change child (p s 0) (r s 0 false) = 0
    rw [fix s 0 hb (hp0 hb s),hp0 hb s]
    rfl
  · intro s i j u v m hu hv
    change child (p s (slot (wing M s i j))) (r s (slot (wing M s i j))
      (upper (wing M s i j))) = u
    rw [wing,slot_child,upper_child,order s i j u v m hu hv,← hu,child_slot]

theorem positioned_of (rank : Ranked b R M p)
    (hp0 : b = true → ∀ s, p s 0 = 0)
    (hq : ∀ s i, slot (q s i) = p s (slot i)) (kids : SortedKids b R M p q)
    (r : Perms) (hr : ∀ s i, r (!s) (leaf b i) = leaf b (q s i)) :
    Positioned b (renamed R r) M := by
  have ac (s : Bool) (u : Fin 12) : active b u ↔ active b (q s u) := by
    have key : ∀ a k, active a k ↔ a = false ∨ slot k ≠ 0 := by decide
    rw [key,key,hq]
    cases e : b
    · simp
    · have f : p s (slot u) ≠ 0 ↔ slot u ≠ 0 := by
        have z : p s (slot u) ≠ p s 0 ↔ slot u ≠ 0 := (p s).injective.ne_iff
        rwa [hp0 e s] at z
      simp [f]
  have mv (s : Bool) (u v : Fin 12) :
      Meet b (renamed R r) s u v ↔ Meet b R s (q s u) (q (!s) v) := by
    have a := hr (!s) v
    rw [Bool.not_not] at a
    unfold Meet
    rw [ac s u,ac (!s) v,renamed_side,Cage70.MaxRoot.relabel,a,hr]
  intro s u v
  rw [mv,rank]
  constructor
  · intro m
    have l := kids s _ _ _ _ m (hq s u) (hq (!s) v)
    have c := kids (!s) (slot v) (slot u) _ _ m.rev (hq (!s) v) (by
      rw [Bool.not_not]; exact hq s u)
    exact ⟨cross_iff.mpr ⟨_,_,m,hq s u,hq (!s) v⟩,(q s).injective l.symm,
      (q (!s)).injective c.symm⟩
  · rintro ⟨edge,hu,hv⟩
    obtain ⟨a,d,m,ha,hd⟩ := cross_iff.mp edge
    have x : q s u = a := (congrArg (q s) hu).trans (kids s _ _ _ _ m ha hd)
    have y : q (!s) v = d := (congrArg (q (!s)) hv).trans
      (kids (!s) (slot v) (slot u) _ _ m.rev hd (by rw [Bool.not_not]; exact ha))
    rwa [x,y]

theorem Positioned.claim {s : Bool} {i j : I} (al : Positioned b R M)
    (e : orient M s i j = true) :
    Meet b R s (wing M s i j) (wing M (!s) j i) := by
  apply (al _ _ _).mpr
  have key (a : Bool) (x y : I) : slot (wing M a x y) = x := slot_child _ _
  rw [key,key]
  exact ⟨e,rfl,rfl⟩

end Cage70.Twins
#print axioms Cage70.Twins.Ranked.children
#print axioms Cage70.Twins.positioned_of
#print axioms Cage70.Twins.Positioned.claim
