import W51WallDriverIndependence

/-! Hee-San's R2 asks for a witness at a black driver time at which the
western boundary equals the next driver bit. Off the common exceptional
list, the same terminal row admits finite bounded histories that hit
every black phase or miss every black phase of any prescribed driver.
This is a finite-horizon comparison under the full terminal constraint. -/
namespace W51.WallR2Ambiguity

open W51.WallImageDensity W51.WallIntegerFibre W51.WallFibreExceptions
open W51.ForcedPacked W51.SevenHistory

theorem realize (w v b : Nat → Bool) (M k m r y : Nat) (positive : 0<k)
    (width : M+k=r+5*k*m) (outside : y∉bank (2^(5*k)) (missing k) (2^r) m)
    (hit : y∈outputs w M k) :
    ∃ z, z<2^M ∧ rows v z k=y ∧ ∀ t, t<k → cells v z t 0=b t := by
  obtain ⟨x,hx,rfl⟩ := (output_spec w M k y).mp hit
  let code := pack b k 0
  obtain ⟨z,hz,eq⟩ := all_codes_forced w v M k m r x positive width hx outside code (packed_bound _ _ _)
  refine ⟨z,hz,congrArg Prod.fst eq,?_⟩
  intro t ht
  have both : history v k z=code := congrArg Prod.snd eq
  have bit := congrArg (fun n : Nat => n.testBit t) both
  change (pack (fun i => cells v z i 0) k 0).testBit t=(pack b k 0).testBit t at bit
  rw [packed_value _ _ _ _ ht,packed_value _ _ _ _ ht,Nat.zero_add] at bit
  exact bit

theorem both_black_time_laws (w v : Nat → Bool) (M k m r y : Nat) (positive : 0<k)
    (width : M+k=r+5*k*m) (outside : y∉bank (2^(5*k)) (missing k) (2^r) m)
    (hit : y∈outputs w M k) :
    ∃ z u, z<2^M ∧ u<2^M ∧ z≠u ∧ rows v z k=y ∧ rows v u k=y ∧
      ∀ t, t<k → v t=true →
        cells v z t 0=v (t+1) ∧ cells v u t 0≠v (t+1) := by
  obtain ⟨z,hz,ez,agree⟩ := realize w v (fun t => v (t+1)) M k m r y positive width outside hit
  obtain ⟨u,hu,eu,opposite⟩ := realize w v (fun t => !v (t+1)) M k m r y positive width outside hit
  have never (q : Bool) : (!q)≠q := by cases q <;> decide
  have different : z≠u := by
    intro eq
    have zero := opposite 0 positive
    rw [← eq,agree 0 positive] at zero
    exact never (v (0+1)) zero.symm
  refine ⟨z,u,hz,hu,different,ez,eu,?_⟩
  intro t ht _
  exact ⟨agree t ht,fun eq => never (v (t+1)) ((opposite t ht).symm.trans eq)⟩

#print axioms realize
#print axioms both_black_time_laws
end W51.WallR2Ambiguity
