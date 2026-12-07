import WilsonHaar
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPolynomial.Basic
namespace W9061591.MaxwellSectors
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Maxwell
private def wt {g : GaugeGroup} (B : Coordinates g) (i : B.Key) : ℕ := i.1+2

theorem finite_monomials {g : GaugeGroup} (B : Coordinates g) (d : ℕ) :
    {s : B.Key →₀ ℕ | Finsupp.weight (wt B) s ≤ d}.Finite := by
  classical
  let K := (j : Fin (d+1)) × Fin (B.rank j.val)
  let D := {s : B.Key →₀ ℕ // Finsupp.weight (wt B) s ≤ d}
  let key : K → B.Key := fun k => ⟨k.1.val,k.2⟩
  have coeffBound (s : D) (i : B.Key) : s.val i ≤ d :=
    (Finsupp.le_weight (wt B) (s := i) (by dsimp [wt]; omega) s.val).trans s.property
  let encode : D → K → Fin (d+1) := fun s k => ⟨s.val (key k), Nat.lt_succ_of_le (coeffBound s _)⟩
  have absent (s : D) {j : ℕ} (hj : d < j) (n : Fin (B.rank j)) : s.val ⟨j,n⟩ = 0 := by
    by_contra hn
    have bad := (Finsupp.le_weight_of_ne_zero' (wt B) hn).trans s.property
    change j+2 ≤ d at bad
    omega
  change Finite D
  apply Finite.of_injective encode
  intro s t eq
  apply Subtype.ext
  apply Finsupp.ext
  rintro ⟨j,n⟩
  by_cases small : j ≤ d
  · let k : K := ⟨⟨j,Nat.lt_succ_of_le small⟩,n⟩
    exact congrArg (fun e : K → Fin (d+1) => (e k).val) eq
  · exact (absent s (Nat.lt_of_not_ge small) n).trans (absent t (Nat.lt_of_not_ge small) n).symm

def sector {g : GaugeGroup} (B : Coordinates g) (d : ℕ) : Submodule ℂ B.Pol where
  carrier := {p | B.Admissible d p}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => by simp⟩
  add_mem' := by
    intro p q hp hq
    exact ⟨Submodule.add_mem _ hp.1 hq.1,fun u A => by simp only [map_add,hp.2 u A,hq.2 u A]⟩
  smul_mem' := by
    intro c p hp
    exact ⟨Submodule.smul_mem _ c hp.1,fun u A => by simp only [map_smul,hp.2 u A]⟩
theorem mem_sector {g : GaugeGroup} (B : Coordinates g) (d : ℕ) (p : B.Pol) :
    p ∈ sector B d ↔ B.Admissible d p := Iff.rfl
theorem sector_finite {g : GaugeGroup} (B : Coordinates g) (d : ℕ) : FiniteDimensional ℂ (sector B d) := by
  let S := MvPolynomial.restrictSupport ℂ {s : B.Key →₀ ℕ | Finsupp.weight (wt B) s ≤ d}
  have hf : FiniteDimensional ℂ S := by
    let allowed : Set (B.Key →₀ ℕ) := {s | Finsupp.weight (wt B) s ≤ d}
    have hfin : Finite (↥allowed) := finite_monomials B d
    exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℂ allowed)
  have le : sector B d ≤ S := fun _ hp => hp.1
  exact FiniteDimensional.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)
theorem sector_mono {g : GaugeGroup} (B : Coordinates g) : Monotone (sector B) := by
  intro a b hab p hp
  exact ⟨MvPolynomial.restrictSupport_mono ℂ (fun _ hs => hs.trans hab) hp.1,hp.2⟩
end W9061591.MaxwellSectors
