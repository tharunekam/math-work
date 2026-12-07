import W51SponsorInterfaceSearch
import W51SponsorTwoSidedOrbit

/-! The finite-interface search applies to any prescribed periodic word.
One full positive period is long enough to restore the phase of a
candidate after its constant tails have vanished. -/
namespace W51.SponsorPeriodicInterfaces

open Ruliology.CellularAutomata
open Rule30Jen (EventuallyPeriodic)
open Rule30Prize (center)
open Rule30Realization (evol)
open Rule30PeriodTwoSideways (FinConfig)
open W51.SponsorFiniteInterfaces (edge finite_next finite_edge finite_next_of_finite_edge)
open W51.SponsorInterfaceHorizon (row Pass finite_edges represent local_pass)
open W51.SponsorInterfaceSearch (frontier frontier_spec cone_floor)
open W51.SponsorTwoSidedPopulation (counts)
open W51.FinitePopulation (NoSeed peak peak_covers no_seed_iff_horizon count_le_seed)

private theorem finite_iter {x : Int → Bool} (fin : FinConfig x) : ∀ n, FinConfig (evol x n)
  | 0 => fin
  | n+1 => by
    have next := finite_next (finite_iter fin n)
    have same : evol (evol x n) 1=evol x (n+1) := funext (Rule30ZeroBoundaryBarriers.evol_restart x n 1)
    rwa [same] at next

theorem shift_to_finite {x : Int → Bool} {p : Nat} (positive : 0<p)
    (interfaces : FinConfig (edge x)) : FinConfig (evol x p) := by
  obtain ⟨n,rfl⟩ : ∃ n, p=1+n := ⟨p-1,by omega⟩
  have late := finite_iter (finite_next_of_finite_edge interfaces) n
  have same : evol (evol x 1) n=evol x (1+n) := funext (Rule30ZeroBoundaryBarriers.evol_restart x 1 n)
  rwa [same] at late

theorem no_interfaces_iff_empty (b : Nat → Bool) :
    (¬∃ x : Int → Bool, FinConfig (edge x) ∧ ∀ t, evol x t 0=b t) ↔ ∀ M, ∃ h, frontier b M h=[] := by
  have basis : (¬∃ x : Int → Bool, FinConfig (edge x) ∧ ∀ t, evol x t 0=b t) ↔ NoSeed (Pass b) := by
    constructor
    · intro no y all
      exact no ⟨row (b 0) y,finite_edges _ _,fun t => all t t (Nat.le_refl _)⟩
    · rintro no ⟨x,interfaces,trace⟩
      obtain ⟨y,eq⟩ := represent x interfaces
      have at0 : x 0=b 0 := trace 0
      rw [at0] at eq
      exact no y (fun _ t _ => by rw [eq]; exact trace t)
  rw [basis]
  constructor
  · intro no M
    obtain ⟨g,limit⟩ := (no_seed_iff_horizon counts
      (fun _ _ _ le big t inside => big t (Nat.le_trans inside le)) (local_pass b)).mp no
    let h := peak g (M+1)
    refine ⟨h,List.eq_nil_iff_forall_not_mem.mpr fun y live => ?_⟩
    obtain ⟨_,pass,cost⟩ := (frontier_spec b M h y).mp live
    exact Nat.not_lt_of_ge (peak_covers g (M+1) _ (by omega)) (limit y h pass)
  · intro all y forever
    obtain ⟨h,empty⟩ := all y
    have lo := cone_floor b y h empty y (forever h)
    have hi := count_le_seed counts y (2*h)
    omega

theorem periodic_equivalence (b : Nat → Bool) {p : Nat} (positive : 0<p)
    (clock : ∀ t, b (t+p)=b t) :
    (∀ M, ∃ h, W51.SponsorTwoSidedSearch.frontier b M h=[]) ↔ ∀ M, ∃ h, frontier b M h=[] := by
  rw [←W51.SponsorTwoSidedSearch.finite_test_equivalence,←no_interfaces_iff_empty]
  constructor
  · rintro no ⟨x,interfaces,trace⟩
    apply no ⟨evol x p,shift_to_finite positive interfaces,?_⟩
    intro t
    rw [Rule30ZeroBoundaryBarriers.evol_restart,trace,Nat.add_comm p t,clock]
  · rintro no ⟨x,finite,trace⟩
    exact no ⟨x,finite_edge finite,trace⟩

theorem singleton_of_interface_frontiers
    (escape : ∀ b : Nat → Bool, (∃ p, 0<p ∧ ∀ t, b (t+p)=b t) → (∃ i j, b i≠b j) →
      ∀ M, ∃ h, frontier b M h=[]) : ¬EventuallyPeriodic center := by
  apply W51.SponsorTwoSidedOrbit.singleton_of_all_periodic_frontiers
  intro b period mixed
  obtain ⟨p,positive,clock⟩ := period
  exact (periodic_equivalence b positive clock).mpr (escape b ⟨p,positive,clock⟩ mixed)

#print axioms shift_to_finite
#print axioms no_interfaces_iff_empty
#print axioms periodic_equivalence
#print axioms singleton_of_interface_frontiers
end W51.SponsorPeriodicInterfaces
