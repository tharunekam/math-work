import OddRealRarity
import CircleShellBudget

namespace Erdos132.UnitShellRarity

open Polynomial PhysicalOddSpokes OddGridSpectrum OddOrbitPure OddRealRarity
open scoped Polynomial Classical

theorem two_neighbors (G : Finset ℂ) (circle : ∀x∈G,‖x‖=1) {z : ℂ} (nz : z≠0) (d : ℂ) :
    (G.filter (fun x => sqd z x=d)).card≤2 := by
  classical
  let w := (starRingEnd ℂ) z
  let p : ℂ[X] := C w*X^2+C (d-z*w-1)*X+C z
  have pn : p≠0 := by
    intro eq
    have zero := congrArg (fun f : ℂ[X] => f.eval 0) eq
    exact nz (by simpa [p] using zero)
  have roots : (G.filter (fun x => sqd z x=d)).val⊆p.roots := by
    intro x hx
    obtain ⟨xG,eq⟩ := Finset.mem_filter.mp hx
    have unit := circle x xG
    have xn := nonzero_of_unit unit
    change (((dist z x)^2 : ℝ):ℂ)=d at eq
    rw [squared z x unit] at eq
    have scaled := congrArg (fun v : ℂ => v*x) eq
    change (z*w+1-(w*x+z/x))*x=d*x at scaled
    have simplify : (z*w+1-(w*x+z/x))*x=(z*w+1)*x-(w*x^2+z) := by
      field_simp [xn] <;> ring
    rw [simplify] at scaled
    apply (Polynomial.mem_roots pn).mpr
    change p.eval x=0
    simp only [p,eval_add,eval_mul,eval_C,eval_X,eval_pow]
    linear_combination -scaled
  have degree : p.natDegree≤2 := by dsimp [p];compute_degree
  exact (Polynomial.card_le_degree_of_subset_roots roots).trans degree


theorem true_square {x y : ℂ} {d : ℝ} (pos : 0≤d) : sqd x y=((d^2:ℝ):ℂ) ↔ dist x y=d := by
  constructor
  · intro eq
    have eqR : (dist x y)^2=d^2 := Complex.ofReal_injective eq
    exact (pow_left_inj₀ dist_nonneg pos (by decide : (2:ℕ)≠0)).mp eqR
  · intro eq
    exact congrArg (fun t : ℝ => ((t^2 : ℝ):ℂ)) eq

/-- Every positive observed chord outside the nonunit noncentral banks
is rare. The optional center can meet the separate radius-d shell. -/
theorem rare_chord (A : Finset ℂ) {d : ℝ} (pos : 0≤d) (diff : d≠1)
    (present : ((d^2:ℝ):ℂ)∈palette A)
    (pairs : ∀x∈A,∀y∈A,x≠y → x≠0 → y≠0 → dist x y=d → ‖x‖=1 ∧ ‖y‖=1) :
    ((d^2:ℝ):ℂ)∈rare A := by
  classical
  let U := A.filter (fun x => ‖x‖=1)
  let W := A.filter (fun x => ‖x‖=d)
  let R (x y : ℂ) := sqd x y=((d^2:ℝ):ℂ)
  have subU : U⊆A := Finset.filter_subset _ _
  have subW : W⊆A := Finset.filter_subset _ _
  have apart : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro x a b
    exact diff ((Finset.mem_filter.mp b).2.symm.trans (Finset.mem_filter.mp a).2)
  have sizes : ∀x∈U,(U.filter (R x)).card≤2 := by
    intro x hx
    exact two_neighbors U (fun _ h => (Finset.mem_filter.mp h).2)
      (nonzero_of_unit (Finset.mem_filter.mp hx).2) _
  have bound := CircleShellBudget.estimate A U W 0 R subU subW apart sizes (by
    intro x hx y hy ne hit
    have eq := (true_square pos).mp hit
    by_cases zero : x=0
    · right;left
      refine ⟨zero,Finset.mem_filter.mpr ⟨hy,?_⟩⟩
      simpa [zero,dist_eq_norm] using eq
    by_cases zero' : y=0
    · right;right
      refine ⟨zero',Finset.mem_filter.mpr ⟨hx,?_⟩⟩
      simpa [zero',dist_eq_norm] using eq
    obtain ⟨ux,uy⟩ := pairs x hx y hy ne zero zero' eq
    exact Or.inl ⟨Finset.mem_filter.mpr ⟨hx,ux⟩,Finset.mem_filter.mpr ⟨hy,uy⟩⟩)
  exact Finset.mem_filter.mpr ⟨present,bound⟩

#print axioms two_neighbors
#print axioms true_square
#print axioms rare_chord

end Erdos132.UnitShellRarity
