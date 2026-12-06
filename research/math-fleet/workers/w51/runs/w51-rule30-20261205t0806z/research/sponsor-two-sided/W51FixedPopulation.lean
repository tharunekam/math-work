import W51FinitePopulation

/-! Compactness at a single fixed population budget. The obstruction
horizon is uniform over all possible locations of the black cells. -/
namespace W51.FixedPopulation

open W51.FinitePopulation

theorem weight_local {w} (c : Counts w) (n y h : Nat)
    (agree : ∀ j, j<h → n.testBit j=y.testBit j) : w n h=w y h := by
  induction h with
  | zero => rw [c.zero,c.zero]
  | succ h ih =>
    rw [c.succ,c.succ,ih (fun j small => agree j (by omega)),agree h (by omega)]

theorem fixed_deadline {P w} (c : Counts w) (closed : Closed P) (locality : Local P) (M : Nat) :
    (∀ y, ¬∀ h, P y h ∧ w y (2*h)≤M) ↔ ∃ H, ∀ y, P y H → M<w y (2*H) := by
  constructor
  · intro no
    let Q := fun y h => P y h ∧ w y (2*h)≤M
    have cQ : Closed Q := fun y a b le h =>
      ⟨closed y a b le h.1,Nat.le_trans (monotone c y _ _ (by omega)) h.2⟩
    have lQ : Local Q := fun n y h bits good =>
      ⟨locality n y h bits good.1,by rw [←weight_local c n y (2*h) bits]; exact good.2⟩
    obtain ⟨g,bound⟩ := (no_seed_iff_horizon c cQ lQ).mp no
    let H := peak g (M+1)
    refine ⟨H,fun y ok => ?_⟩
    apply Classical.byContradiction
    intro small
    have weight : w y (2*H)≤M := by omega
    have short := bound y H ⟨ok,weight⟩
    have ceiling := peak_covers g (M+1) (w y (2*H)) (by omega)
    change g (w y (2*H))≤H at ceiling
    omega
  · rintro ⟨H,large⟩ y all
    exact Nat.not_lt_of_ge (all H).2 (large y (all H).1)

#print axioms weight_local
#print axioms fixed_deadline
end W51.FixedPopulation
