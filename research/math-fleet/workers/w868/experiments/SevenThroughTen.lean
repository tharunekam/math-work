import W868Draft.SevenCatalogueFinish
import W868Draft.SevenThreeExtension
import W868Draft.TenStructure
import Mathlib.Logic.Equiv.Fin.Basic

namespace W868.SevenFamily

open SimpleGraph W868.CriticalBlocks W868.SatProfiles

def UniversalFamily : Prop := ∀ R : Relation 7, (∀ i, R i i=false) →
  (∀ i j, R i j=R j i) → ¬Four R → HasFamily (fun i j => R i j=true)

private theorem no_four {T : Type*} (G : SimpleGraph T) (free : G.CliqueFree 4)
    (a b c d : T) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  let f : Fin 4 → T := ![a,b,c,d]
  have linked (i j : Fin 4) (ne : i≠j) : G.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> simp_all [f,SimpleGraph.adj_comm]
  let hom : completeGraph (Fin 4) →g G := ⟨f,fun h => linked _ _ h⟩
  have injective : Function.Injective f := fun i j eq => Classical.byContradiction
    (fun ne => (linked i j ne).ne eq)
  exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy injective⟩) free

theorem colour_seven_plus_three (universal : UniversalFamily) {X : Type*} (G : SimpleGraph X)
    (free : G.CliqueFree 4) (e : V ⊕ Fin 3 ≃ X)
    (independent : ∀ x y : Fin 3, ¬G.Adj (e (Sum.inr x)) (e (Sum.inr y))) :
    G.Colorable 4 := by
  classical
  let v (x : V) := e (Sum.inl x)
  let z (x : Fin 3) := e (Sum.inr x)
  let R : Relation 7 := fun i j => decide (G.Adj (v i) (v j))
  have reflects (i j : V) : R i j=true ↔ G.Adj (v i) (v j) := by simp [R]
  have sym (i j : V) : R i j=R j i := Bool.eq_iff_iff.mpr
    ⟨fun h => (reflects _ _).mpr ((reflects _ _).mp h).symm,
     fun h => (reflects _ _).mpr ((reflects _ _).mp h).symm⟩
  have clear : ¬Four R := by
    rintro ⟨a,b,c,d,ab,ac,ad,bc,bd,cd⟩
    exact no_four G free _ _ _ _ ((reflects _ _).mp ab) ((reflects _ _).mp ac)
      ((reflects _ _).mp ad) ((reflects _ _).mp bc) ((reflects _ _).mp bd) ((reflects _ _).mp cd)
  have fam := universal R (fun i => by simp [R]) sym clear
  let N (x : Fin 3) (i : V) := G.Adj (z x) (v i)
  obtain ⟨f,g,paintH,paintN⟩ := extend_three (fun i j => R i j=true) N fam
    (fun x i j k xi xj xk ij ik jk => no_four G free _ _ _ _ xi xj xk
      ((reflects _ _).mp ij) ((reflects _ _).mp ik) ((reflects _ _).mp jk))
  let F : X → Fin 4 := fun x => Sum.elim f g (e.symm x)
  refine ⟨SimpleGraph.Coloring.mk F ?_⟩
  intro x y xy
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  cases x with
  | inl i =>
    cases y with
    | inl j => simpa [F] using paintH i j ((reflects _ _).mpr xy)
    | inr j => simpa [F] using paintN j i xy.symm
  | inr i =>
    cases y with
    | inl j => simpa [F] using (paintN i j xy).symm
    | inr j => exact False.elim (independent i j xy)

private theorem covered_template (universal : UniversalFamily) (s : W868.SatProfiles.Four)
    (shape : s=(1,2,2,4) ∨ s=(1,2,3,3) ∨ s=(2,2,2,3)) : AllowsFour s := by
  intro G free mask
  let e : V ⊕ Fin 3 ≃ Fin 10 := finSumFinEquiv
  apply colour_seven_plus_three universal G free e
  have absent : ∀ x y : Fin 3, weakMask s (e (.inr x)) (e (.inr y))=some false := by
    rcases shape with rfl | rfl | rfl <;> decide
  intro x y adj
  exact Bool.noConfusion ((mask _ _ false (absent x y)).mp adj)

/-- The seven-colouring extension theorem implies the whole order-ten
four-colouring bound with no constraints on the number of edges. -/
theorem through_ten_of_family (universal : UniversalFamily) {X : Type*} [Fintype X]
    (G : SimpleGraph X) (small : Fintype.card X ≤ 10) (free : G.CliqueFree 4) : G.Colorable 4 :=
  ten_of_three_templates (covered_template universal _ (Or.inl rfl))
    (covered_template universal _ (Or.inr (Or.inl rfl))) (covered_template universal _ (Or.inr (Or.inr rfl)))
    G small free

end W868.SevenFamily

#print axioms W868.SevenFamily.colour_seven_plus_three
#print axioms W868.SevenFamily.through_ten_of_family
