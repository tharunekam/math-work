import WeightedOldEdges
import WeightedOldNeighbors

namespace Erdos132.WeightedOldGeometry

open OddGridAxis OddGridSpectrum OddOrbitPure OddRealRarity PhysicalOddSpokes
open TorsionRowsPhysical TorsionOldBanks TorsionPhysicalDensity
open scoped Classical BigOperators

theorem marked_old {q : ℕ} (pos : 0<q) {B : Finset ℂ} (gridB : B⊆grid q) :
    palette B ⊆ positiveOld q := by
  classical
  intro d hd
  obtain ⟨⟨x,y⟩,he,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨xb,yb,xy⟩ := Finset.mem_offDiag.mp he
  refine Finset.mem_erase.mpr ⟨?_,grid_label pos (gridB xb) (gridB yb)⟩
  exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (dist_pos.mpr xy).ne')

theorem palette_bound {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q)
    (cop : Nat.Coprime 2 q) (odd : Odd q) (three : 2<q) (A B G : Finset ℂ)
    (bA : B⊆A) (gridB : B⊆grid q) {b : ℂ} (bG : b∈G) (bg : b∈grid q)
    (nz : ∀v∈G,v≠0) (cover : ∀y∈A,y≠0 → ∃v∈G,related q v y) :
    (palette B).card ≤ (rare A).card + 4*(2*G.card-1) := by
  classical
  let U := A.filter (fun x => ‖x‖=1)
  let K := A\U
  let X := K.erase 0
  let P := palette B \ rare A
  let M := 4*(2*G.card-1)
  have usub : U⊆A := Finset.filter_subset _ _
  have xs : X.card ≤ K.card := Finset.card_le_card (Finset.erase_subset _ _)
  have sizes : A.card=U.card+K.card := by
    have h : K.card+U.card=A.card := Finset.card_sdiff_add_card_eq_card usub
    omega
  have pos : 0<q := by omega
  have pOld : P⊆positiveOld q :=
    fun d hd => marked_old pos gridB (Finset.mem_sdiff.mp hd).1
  have noUnit : (1:ℂ)∉positiveOld q := by
    obtain ⟨a,ha⟩ := odd
    have eq : q=2*a+1 := by omega
    intro h
    have raw := Finset.mem_of_mem_erase h
    rw [eq] at raw
    exact radial_missing a raw
  have unit (u : ℂ) (hu : u∈U) : ‖u‖=1 := (Finset.mem_filter.mp hu).2
  have tail (x : ℂ) (xa : x∈A) (nx : x∉X) : x∈U ∨ x=0 := by
    by_cases h : x∈U
    · exact Or.inl h
    · right
      by_contra xn
      exact nx (Finset.mem_erase.mpr ⟨xn,Finset.mem_sdiff.mpr ⟨xa,h⟩⟩)
  have need (d : ℂ) (hd : d∈P) :
      2*A.card < (A.offDiag.filter fun e => sqd e.1 e.2=d).card := by
    have h := Finset.mem_sdiff.mp hd
    by_contra! small
    exact h.2 (Finset.mem_filter.mpr ⟨palette_mono bA h.1,small⟩)
  have internal (d : ℂ) (_ : d∈P) :
      ((U ×ˢ U).filter fun e => sqd e.1 e.2=d).card≤2*U.card := by
    apply CircleShellBudget.internal
    intro u hu
    exact UnitShellRarity.two_neighbors U unit (nonzero_of_unit (unit u hu)) d
  have covers (x : ℂ) (xa : x∈A) (y : ℂ) (ya : y∈A) (ne : x≠y) (hit : sqd x y∈P) :
      (x∈U ∧ y∈U) ∨ x∈X ∨ y∈X := by
    by_cases xx : x∈X
    · exact Or.inr (Or.inl xx)
    by_cases yy : y∈X
    · exact Or.inr (Or.inr yy)
    have old := pOld hit
    rcases tail x xa xx with ux|zx <;> rcases tail y ya yy with uy|zy
    · exact Or.inl ⟨ux,uy⟩
    · exfalso
      apply noUnit
      simpa [sqd,dist_eq_norm,zy,unit x ux] using old
    · exfalso
      apply noUnit
      simpa [sqd,dist_eq_norm,zx,unit y uy] using old
    · exact (ne (zx.trans zy.symm)).elim
  have rows (x : ℂ) (hx : x∈X) :
      (A.filter fun y => sqd x y∈P).card≤M+1 := by
    obtain ⟨xn,xk⟩ := Finset.mem_erase.mp hx
    obtain ⟨xa,notU⟩ := Finset.mem_sdiff.mp xk
    have off : ‖x‖≠1 := fun one => notU (Finset.mem_filter.mpr ⟨xa,one⟩)
    apply (Finset.card_le_card (show (A.filter fun y => sqd x y∈P) ⊆
      (A.filter fun y => sqd x y∈positiveOld q) from fun y hy =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,pOld (Finset.mem_filter.mp hy).2⟩)).trans
    exact WeightedOldNeighbors.row hz cop three A G bG bg nz cover xn off
  have costs := WeightedOldEdges.charge A U X P sqd (M+1) symmetric need internal covers rows
  have count : P.card≤M := WeightedOldEdges.cancel sizes xs costs
  have back : (palette B).card≤P.card+(rare A).card := Finset.card_le_card_sdiff_add_card
  omega

theorem geometry {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) (A B : Finset ℂ) (gridB : B⊆grid q)
    (bA : B⊆A) (occupied : B.Nonempty) :
    ∃ g : ℕ, 1≤g ∧ B.card≤2*(palette B).card+1 ∧
      (palette B).card≤(rare A).card+4*(2*g-1) ∧
      B.card^2*g≤((palette A).card+1)*(2*B.card+8*(g-1)) := by
  classical
  have pos : 0<q := by omega
  obtain ⟨b,hb⟩ := occupied
  have bu := unit_of_root pos.ne' ((mem_grid pos).mp (gridB hb))
  obtain ⟨G,bG,gA,nz,apart,cover⟩ :=
    TorsionRepresentatives.physical pos A (bA hb) (nonzero_of_unit bu)
  have gpos : 0<G.card := Finset.card_pos.mpr ⟨b,bG⟩
  exact ⟨G.card,gpos,marked_count pos gridB hb,
    palette_bound hz cop odd three A B G bA gridB bG (gridB hb) nz cover,
    incidence hz cop three A B G gridB bA gA nz apart gpos⟩

#print axioms marked_old
#print axioms palette_bound
#print axioms geometry

end Erdos132.WeightedOldGeometry