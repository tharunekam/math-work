import W51SponsorTwoSidedPopulation

/-! Finite-horizon form of Rule 30's left permutivity. The full
right half and the entire output trace are unnecessary at finite depth. -/
namespace W51.FiniteConeReconstruction

open Ruliology.CellularAutomata
open Rule30Realization (evol)
open Rule30Jen (rule)
open W51.SponsorTwoSidedPopulation (cone)

private theorem cancel (a b c d : Bool) : (rule a c d != rule b c d)=(a != b) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem west_edge_difference (x y : Int → Bool) (t : Nat) (p : Int)
    (interior : ∀ q, p-t<q → q≤p+t → x q=y q) :
    (evol x t p != evol y t p)=(x (p-t) != y (p-t)) := by
  induction t generalizing p with
  | zero => simp [evol]
  | succ t ih =>
    have middle := cone x y t p fun q lo hi => interior q (by omega) (by omega)
    have east := cone x y t (p+1) fun q lo hi => interior q (by omega) (by omega)
    have west := ih (p-1) (fun q lo hi => interior q (by omega) (by omega))
    simp only [evol,middle,east,cancel,west]
    rw [show p-1-(t:Int)=p-(t+1:Nat) by omega]

theorem recover (x y : Int → Bool) (h : Nat)
    (right : ∀ p : Int, 0≤p → p≤h → x p=y p)
    (trace : ∀ t, t≤h → evol x t 0=evol y t 0) :
    ∀ p, -(h:Int)≤p → p≤h → x p=y p := by
  have grow (d : Nat) : d≤h → ∀ p, -(d:Int)≤p → p≤d → x p=y p := by
    induction d with
    | zero =>
      intro _ p lo hi
      exact right p (by omega) (by omega)
    | succ d ih =>
      intro room p lo hi
      by_cases pos : 0≤p
      · exact right p pos (by omega)
      by_cases edge : p=-(d+1:Nat)
      · have diff := west_edge_difference x y (d+1) 0 (fun q west east => by
          by_cases nonneg : 0≤q
          · exact right q nonneg (by omega)
          · exact ih (by omega) q (by omega) (by omega))
        rw [trace _ room] at diff
        have pos_eq : 0-((d+1 : Nat):Int)=p := by omega
        rw [pos_eq] at diff
        cases hx : x p <;> cases hy : y p <;> simp_all
      · exact ih (by omega) p (by omega) (by omega)
  exact grow h (Nat.le_refl _)

#print axioms west_edge_difference
#print axioms recover
end W51.FiniteConeReconstruction
