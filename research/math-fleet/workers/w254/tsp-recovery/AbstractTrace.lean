import OracleMath
import SwapErase

namespace OMA.TspRecovery
open OMA.S_mo_515627

/-- A sequence of selections after the first endpoint has been emitted. Each
query may make its own choice among optimal paths on the current active set. -/
inductive TailTrace (w : Nat → Nat → ℝ) (b : Nat) : Nat → List Nat → List Nat → Prop where
  | single (a : Nat) : TailTrace w b a [b] [b]
  | take {a : Nat} {U t : List Nat} (i : Nat) (hi : i < U.length) (hk : 2 ≤ U.length)
      (answer : ∃ s, PinnedOptimal w a b U (labelAt U i :: s))
      (next : TailTrace w b (labelAt U i) (swapErase U i) t) :
      TailTrace w b a U (labelAt U i :: t)

theorem TailTrace.optimal {w : Nat → Nat → ℝ} {b a : Nat} {U t : List Nat}
    (trace : TailTrace w b a U t) : PinnedOptimal w a b U t := by
  induction trace with
  | single a => exact last_pinned w a b
  | @take a U t i hi hk answer next ih =>
    obtain ⟨s,best⟩ := answer
    have hs : s ≠ [] := by
      intro e
      have len := best.1.length_eq
      rw [e] at len
      simp only [List.length_cons,List.length_nil] at len
      omega
    exact extend_pinned best hs (swapErase_perm_tail hi best.1).symm ih

theorem first_query (oracle : EdgeOracle) (valid : validEndpoints oracle)
    (U : List Nat) (hu : U.Nodup) (hk : 2 ≤ U.length)
    (q w : Nat → Nat → ℝ) (symm : ∀ i j, w i j=w j i) (mat : MatrixFor U q w) :
    let ans := oracle U.length q
    ans.1 < U.length ∧ ans.2 < U.length ∧ ∃ s,
      PathOptimal w U (labelAt U ans.1 :: s) ∧ s.getLast?=some (labelAt U ans.2) := by
  dsimp only
  obtain ⟨hi,hj,r,hf,hl,best⟩ := oracle_route oracle valid U hu hk q w symm mat
  refine ⟨hi,hj,r.middle++[r.finish],?_,?_⟩
  · rw [← hf]
    change PathOptimal w U r.vertices
    refine ⟨best.1,?_⟩
    intro s hs
    have len := hs.length_eq
    obtain ⟨z,hz⟩ := route_of_list s (by rw [len]; exact hk)
    rw [← hz,pathCost_vertices,pathCost_vertices]
    exact best.2 z (hz.symm ▸ hs)
  · simp [hl]

theorem recover_first {w : Nat → Nat → ℝ} {U s t : List Nat} {i b : Nat}
    (hi : i < U.length) (first : PathOptimal w U (labelAt U i :: s))
    (last : s.getLast?=some b) (trace : TailTrace w b (labelAt U i) (swapErase U i) t) :
    PathOptimal w U (labelAt U i :: t) :=
  extend_first first last (swapErase_perm_tail hi first.1).symm trace.optimal

theorem seed_from_previous {U s : List Nat} {b : Nat} (hk : 2 ≤ U.length)
    (live : s.Perm U) (terminal : s.getLast?=some b) :
    ∃ r : Route Nat, r.vertices.Perm U ∧ r.endsAt b := by
  obtain ⟨r,hr⟩ := route_of_list s (by rw [live.length_eq]; exact hk)
  obtain ⟨_,last⟩ := route_ends r
  rw [hr] at last
  exact ⟨r,hr.symm ▸ live,Or.inr (Option.some.inj (last.symm.trans terminal))⟩

/-- If the physical deletion leaves only one active label, that label is
the preserved endpoint of the oracle witness. -/
theorem singleton_terminal {x b : Nat} {s : List Nat}
    (live : s.Perm [x]) (last : s.getLast?=some b) : x=b := by
  have e := List.perm_singleton.mp live
  subst s
  exact Option.some.inj last

end OMA.TspRecovery
