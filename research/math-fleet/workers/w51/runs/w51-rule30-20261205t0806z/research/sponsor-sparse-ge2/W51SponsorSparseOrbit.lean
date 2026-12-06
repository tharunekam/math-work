import W51SponsorSparseSearch

/-! Transfer finite GE2 population certificates to the actual singleton
orbit under an eventually alternating center. The normalization and
left-row identities are the sponsor's Rule30PeriodTwoWidth13 theorems. -/
namespace W51.SponsorSparseOrbit

open Ruliology.CellularAutomata
open Rule30PeriodTwoWidth13
open Rule30Jen Rule30Prize Rule30PeriodTwo

theorem white_after (T U : Nat) (alt : AltFrom T) :
    ∃ k, U≤k ∧ cell (T+2*k+1) (-1)=false := by
  apply Classical.byContradiction
  intro none
  apply not_eventually_const (rowNat T) (2*U)
  intro t ht
  rw [tr_rowNat T (alt_guard0 alt) t]
  rcases exists_half t with ⟨j,rfl|rfl⟩
  · exact m1_even alt j
  · rw [show T+(2*j+1)=T+2*j+1 by omega]
    cases e : cell (T+2*j+1) (-1) with
    | false => exact (none ⟨j,by omega,e⟩).elim
    | true => rfl

theorem all_late_floors (T : Nat) (alt : AltFrom T) :
    ∃ K, ∀ k, K≤k → cell (T+2*k+1) (-1)=false → ∀ M h m,
      W51.SponsorSparseSearch.frontier M h=[] → h≤m →
      M<wtH (2*m) (rowNat (T+2*k+1)) := by
  obtain ⟨K,profile⟩ := lang_GE2 T alt
  refine ⟨K,fun k hk white M h m empty late => ?_⟩
  apply W51.SponsorSparseSearch.floor_at_or_after M h empty m _ late
  have trace : tr (rowNat (T+2*k+1)) = fun s => cell (T+2*k+1+s) (-1) :=
    funext (tr_rowNat _ (alt_guard alt k))
  rw [trace]
  exact profile k hk white m

theorem recurring_floors {T0 : Nat} (period : ∀ t, T0≤t → center (t+2)=center t) :
    ∀ U, ∃ t, U≤t ∧ cell t (-1)=false ∧ ∀ M h m,
      W51.SponsorSparseSearch.frontier M h=[] → h≤m → M<wtH (2*m) (rowNat t) := by
  obtain ⟨T,alt⟩ := normalize period
  obtain ⟨K,large⟩ := all_late_floors T alt
  intro U
  obtain ⟨k,both,white⟩ := white_after T (max K U) alt
  refine ⟨T+2*k+1,by omega,white,large k (by omega) white⟩

#print axioms white_after
#print axioms all_late_floors
#print axioms recurring_floors
end W51.SponsorSparseOrbit
