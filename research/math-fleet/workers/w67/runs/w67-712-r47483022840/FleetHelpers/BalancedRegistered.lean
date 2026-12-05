import FleetHelpers.BalancedAttainment
import FleetHelpers.Tripartite
import FleetHelpers.BlowupCount

noncomputable section
namespace FleetHelpers.BalancedRegistered
open FleetHelpers.BalancedOrdinary FleetHelpers.BalancedAttainment

theorem color_rule : ∀ a b c : Fin 3, use a b c ↔ Tripartite.cyclicTriple a b c = true := by
  decide

theorem cyclic_family (m : Fin 3 → ℕ) :
    family m = Tripartite.cyclicEdges (Sigma.fst : Population m → Fin 3) := by
  classical
  ext e
  simp only [family, Tripartite.cyclicEdges, Finset.mem_filter, color_rule]

theorem tetrahedron_free (m : Fin 3 → ℕ) :
    ¬ (family m).ContainsCompleteHypergraph 3 4 := by
  rw [cyclic_family]
  exact Tripartite.cyclicEdges_tetrahedron_free _

/-- For each residue the size of the attaining multipartite example is a lower
bound on the registered maximum over all tetrahedron-free hypergraphs. -/
theorem lower (n q t : ℕ) (h : n+t=3*q) (hq : 0<q) (ht : t≤2) :
    (n:ℤ)^3 + 5*(q:ℤ)^2*n ≤
      6*(Hypergraph.cliqueExtremalNumber n 3 4:ℤ) + (t:ℤ)*((q:ℤ)^2-1) +
        3*q*(n:ℤ)^2 + 3*q*(n:ℤ) := by
  classical
  let m := sizes q t
  have o := order q t hq ht
  have cardn : Fintype.card (Population m)=n := by dsimp only [m]; omega
  have le := Blowup.card_le_extremal_of_equiv (Fintype.equivFin (Population m))
    (family m) (uniform m) (tetrahedron_free m)
  rw [cardn] at le
  have cast : ((family m).card:ℤ) ≤ (Hypergraph.cliqueExtremalNumber n 3 4:ℤ) := by
    exact_mod_cast le
  have eq := attained q t hq ht
  dsimp only at eq
  have hn : 3*(q:ℤ)-t=n := by omega
  rw [hn] at eq
  change ((family (sizes q t)).card:ℤ) ≤ _ at cast
  linarith only [eq,cast]

#print axioms tetrahedron_free
#print axioms lower
end FleetHelpers.BalancedRegistered
