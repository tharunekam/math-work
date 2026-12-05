module
prelude
public import CubicGapDyadic

@[expose] public section
namespace Erdos41.CubicGapMoment
open CrossingHorizon WideDyadicHarmonic CubicGapCharge CubicGapPartition

def squareWeight (f : Nat → Nat) (T j : Nat) := (486*T*(gap f j)^2)/(rank j)^5

theorem square_domination (f : Nat → Nat) (T j K : Nat) (large : K*(rank j)^2≤gap f j) :
    K*((486*T*gap f j)/(rank j)^3)≤squareWeight f T j := by
  let R := rank j
  let G := gap f j
  let N := 486*T*G
  let w := N/R^3
  have cap : w*R^3≤N := Nat.div_mul_le_self _ _
  have positive : 0<R^5 := Nat.pow_pos (Nat.succ_pos j)
  apply (Nat.le_div_iff_mul_le positive).2
  calc
    (K*w)*R^5=(w*R^3)*(K*R^2) := by grind only
    _≤N*G := Nat.mul_le_mul cap large
    _=486*T*G^2 := by dsimp only [N]; grind only

theorem measure_mul_le (xs : List Nat) (w v : Nat → Nat) (K : Nat)
    (each : ∀j∈xs,K*w j≤v j) : K*measure xs w≤measure xs v := by
  induction xs with
  | nil => simp [WideDyadicHarmonic.measure]
  | cons j js ih =>
    change K*(w j+measure js w)≤v j+measure js v
    rw [Nat.mul_add]
    exact Nat.add_le_add (each _ List.mem_cons_self) (ih (fun a ha => each _ (List.mem_cons_of_mem _ ha)))

/-- The logarithmic mean square of the normalized gaps grows beyond
every level, even restricted to the prescribed tail and all sufficiently
late dyadic upper ranks. The finite statement uses one integer cutoff. -/
theorem quadratic_divergence (f : Nat → Nat) (inc : Increasing f)
    (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x)) (m K : Nat) :
    ∃q₀,∀q,q₀≤q → ∃T,0<T ∧ K*q*T≤206640*
      measure (selected m (2^q) K f) (squareWeight f T) := by
  obtain ⟨q₀,late⟩ := CubicGapDyadic.all_late f inc valid m K
  refine ⟨q₀,fun q hq => ?_⟩
  obtain ⟨T,tp,first⟩ := late q hq
  let xs := selected m (2^q) K f
  let w := fun j => (486*T*gap f j)/(rank j)^3
  have second : K*measure xs w≤measure xs (squareWeight f T) :=
    measure_mul_le _ _ _ _ (fun j hj => square_domination f T j K (Nat.le_of_lt (selected_mem.mp hj).2.2))
  change q*T≤206640*measure xs w at first
  have scaled := Nat.mul_le_mul_left K first
  have reorder : K*(206640*measure xs w)=206640*(K*measure xs w) := by ac_rfl
  rw [←Nat.mul_assoc K q T,reorder] at scaled
  exact ⟨T,tp,Nat.le_trans scaled (Nat.mul_le_mul_left _ second)⟩

end Erdos41.CubicGapMoment
#print axioms Erdos41.CubicGapMoment.quadratic_divergence
