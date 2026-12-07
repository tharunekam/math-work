import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos132.CollinearPalette
open Finset
open scoped Classical

/-- A line set whose positive distances exhaust a palette smaller than its
number of sites contains an equally spaced triple starting at its minimum.
Every two different entries of the entire palette are at least that far apart. -/
theorem separated_triple (X D : Finset ℝ) (origin : 0∈X)
    (positive_side : ∀ x∈X, 0≤x) (size : 3≤X.card)
    (distances : ∀ x∈X, ∀ y∈X, x≠y → |x-y|∈D)
    (cap : D.card<X.card) :
    ∃ δ : ℝ, 0<δ ∧ δ∈X ∧ 2*δ∈X ∧
      ∀ r∈D, ∀ s∈D, r≠s → δ≤|r-s| := by
  classical
  let P := X.erase 0
  have inside : P⊆D := by
    intro x hx
    obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
    simpa only [sub_zero,abs_of_nonneg (positive_side x hx)] using
      distances x hx 0 origin ne
  have count : P.card=X.card-1 := Finset.card_erase_of_mem origin
  have equal : P=D := Finset.eq_of_subset_of_card_le inside (by omega)
  have pne : P.Nonempty := Finset.card_pos.mp (by omega)
  let δ := P.min' pne
  have dm : δ∈P := Finset.min'_mem _ _
  have dx : δ∈X := (Finset.mem_erase.mp dm).2
  have dp : 0<δ := lt_of_le_of_ne (positive_side δ dx) (Finset.mem_erase.mp dm).1.symm
  have least (v : ℝ) (mem : v∈P) : δ≤v := Finset.min'_le _ _ mem
  let Q := P.erase δ
  have qcount : Q.card=P.card-1 := Finset.card_erase_of_mem dm
  have qne : Q.Nonempty := Finset.card_pos.mp (by omega)
  let z := Q.min' qne
  have zm : z∈Q := Finset.min'_mem _ _
  have zin := Finset.mem_erase.mp zm
  have zx : z∈X := (Finset.mem_erase.mp zin.2).2
  have dz : δ<z := lt_of_le_of_ne (least z zin.2) zin.1.symm
  have apart : z-δ∈P := by
    rw [equal]
    simpa only [abs_of_pos (sub_pos.mpr dz)] using distances z zx δ dx dz.ne'
  have lower := least (z-δ) apart
  have upper : z-δ≤δ := by
    by_contra! large
    have mq : z-δ∈Q := Finset.mem_erase.mpr ⟨large.ne',apart⟩
    have contra : z≤z-δ := Finset.min'_le _ _ mq
    linarith
  have twice : z=2*δ := by linarith
  refine ⟨δ,dp,dx,twice ▸ zx,?_⟩
  intro r hr s hs nrs
  have rr : r∈X := (Finset.mem_erase.mp (show r∈P from equal.symm ▸ hr)).2
  have ss : s∈X := (Finset.mem_erase.mp (show s∈P from equal.symm ▸ hs)).2
  exact least _ (equal.symm ▸ distances r rr s ss nrs)

/-- The two short consecutive gaps of the row force the three measured spoke
values of any strictly off-line observer to coincide. -/
theorem three_spokes {D : Finset ℝ} {u v w δ : ℝ}
    (separation : ∀ a∈D, ∀ b∈D, a≠b → δ≤|a-b|)
    (hu : u∈D) (hv : v∈D) (hw : w∈D)
    (uv : |u-v|<δ) (vw : |v-w|<δ) : u=v ∧ u=w := by
  have same (a b : ℝ) (aa : a∈D) (bb : b∈D) (ab : |a-b|<δ) : a=b := by
    by_contra ne
    exact (not_lt_of_ge (separation a aa b bb ne)) ab
  exact ⟨same _ _ hu hv uv,(same _ _ hu hv uv).trans (same _ _ hv hw vw)⟩

end Erdos132.CollinearPalette
#print axioms Erdos132.CollinearPalette.separated_triple
#print axioms Erdos132.CollinearPalette.three_spokes
