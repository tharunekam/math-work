import RelativeFieldGrowth

namespace Erdos132.RelativeFiniteTower
open Finset RelativeFieldGrowth ArbitraryFieldRows
open scoped ComplexConjugate Classical

/-- A finite chain of actual retained sites, together with a final
field covering every site of the given ambient configuration. -/
structure Walk (F : IntermediateField ℚ ℂ) (B A : Finset ℂ) where
  s : ℕ
  U : ℕ → Finset ℂ
  K : ℕ → IntermediateField ℚ ℂ
  p : ℕ → ℂ
  sites0 : U 0 = B
  field0 : K 0 = F
  step : ∀ i < s, U (i+1) = insert (p i) (U i)
  nonquadratic : ∀ i < s, OutsideQuadratics (K i) (p i)
  known : ∀ i < s, ∀ z ∈ U i, z ∈ K i
  conjugates : ∀ i < s, ∀ z ∈ U i, conj z ∈ K i
  minimal : ∀ i < s, ∀ L : IntermediateField ℚ ℂ, IsAlgClosed L → K i ≤ L →
    p i ∈ L → conj (p i) ∈ L → K (i+1) ≤ L
  subset : U s ⊆ A
  cover : ∀ z ∈ A, z ∈ K s ∧ conj z ∈ K s

private def prepend {X : Type*} (x : X) (t : ℕ → X) : ℕ → X
  | 0 => x
  | j+1 => t j

private theorem exists_walk_aux (A : Finset ℂ) (m : ℕ) :
    ∀ (F : IntermediateField ℚ ℂ) (B : Finset ℂ), IsAlgClosed F →
      (∀z∈F,conj z∈F) → B ⊆ A → (∀z∈B,z∈F) →
      (A.filter (fun z => z∉F)).card ≤ m → Nonempty (Walk F B A) := by
  classical
  induction m with
  | zero =>
    intro F B cl st sub known left
    have cover (z : ℂ) (za : z∈A) : z∈F := by
      by_contra out
      have pos := card_pos.mpr (show (A.filter (fun x => x∉F)).Nonempty from
        ⟨z,mem_filter.mpr ⟨za,out⟩⟩)
      omega
    exact ⟨{s:=0,U:=fun _ => B,K:=fun _ => F,p:=fun _ => 0,
      sites0:=rfl,field0:=rfl,step:=by intro i hi; omega,nonquadratic:=by intro i hi; omega,
      known:=by intro i hi; omega,conjugates:=by intro i hi; omega,minimal:=by intro i hi; omega,
      subset:=sub,cover:=fun z za => ⟨cover z za,st z (cover z za)⟩}⟩
  | succ m ih =>
    intro F B cl st sub known left
    by_cases remaining : (A.filter (fun z => z∉F)).Nonempty
    · obtain ⟨p,pr⟩ := remaining
      obtain ⟨pa,out⟩ := mem_filter.mp pr
      let G := grow F p
      let C := insert p B
      obtain ⟨inc,pm,cm⟩ := grows F p
      have reduced : A.filter (fun z => z∉G) ⊆ (A.filter (fun z => z∉F)).erase p := by
        intro z hz
        obtain ⟨za,zo⟩ := mem_filter.mp hz
        exact mem_erase.mpr ⟨fun e => zo (e.symm ▸ pm),mem_filter.mpr ⟨za,fun k => zo (inc k)⟩⟩
      have lt := card_le_card reduced
      have one := card_erase_add_one pr
      have nested : C ⊆ A := insert_subset pa sub
      have belongs : ∀ z∈C,z∈G := by
        intro z hz
        rcases mem_insert.mp hz with e|zb
        · exact e.symm ▸ pm
        · exact inc (known z zb)
      obtain ⟨w⟩ := ih G C (closed F p) (stable F p st) nested belongs (by omega)
      refine ⟨{s:=w.s+1,U:=prepend B w.U,K:=prepend F w.K,p:=prepend p w.p,
        sites0:=rfl,field0:=rfl,step:=?_,nonquadratic:=?_,known:=?_,conjugates:=?_ ,
        minimal:=?_,subset:=w.subset,cover:=w.cover}⟩
      · rintro (_|i) hi
        · exact w.sites0
        · exact w.step i (by omega)
      · rintro (_|i) hi
        · exact outside_quadratics cl out
        · exact w.nonquadratic i (by omega)
      · rintro (_|i) hi
        · exact known
        · exact w.known i (by omega)
      · rintro (_|i) hi
        · exact fun z zb => st z (known _ zb)
        · exact w.conjugates i (by omega)
      · rintro (_|i) hi L lc fin xp cp
        · change w.K 0 ≤ L
          rw [w.field0]
          exact RelativeFieldGrowth.minimal F L p lc fin xp cp
        · exact w.minimal i (by omega) L lc fin xp cp
    · have empty := Finset.not_nonempty_iff_eq_empty.mp remaining
      exact ih F B cl st sub known (by simp [empty])

/-- Greedy restriction gives a real, finite retained chain for every
input A and every algebraically closed conjugation-stable starting
field containing the base. No rank or field-tower oracle is assumed. -/
theorem exists_walk (F : IntermediateField ℚ ℂ) (B A : Finset ℂ) (cl : IsAlgClosed F)
    (st : ∀z∈F,conj z∈F) (sub : B ⊆ A) (known : ∀ z∈B,z∈F) : Nonempty (Walk F B A) := by
  exact exists_walk_aux A _ F B cl st sub known le_rfl

end Erdos132.RelativeFiniteTower
#print axioms Erdos132.RelativeFiniteTower.exists_walk
