import FrontierPaths
namespace PentominoOrdinaryFrontier

def pattern (p x y : Nat) : Prop :=
  (p=0 ∧ x=0 ∧ (y=0 ∨ y=2)) ∨
  (p=1 ∧ (x=0 ∨ x=2) ∧ y=0) ∨
  (p=2 ∧ ((x=0 ∧ y=3) ∨ (x=3 ∧ y=2))) ∨
  (p=3 ∧ ((x=2 ∧ y=3) ∨ (x=3 ∧ y=0)))

instance (p x y : Nat) : Decidable (pattern p x y) := by
  unfold pattern
  infer_instance

private theorem phase_table : ∀ (p : Fin 4) (s : Fin 21) (y : Fin 15),
    ((holes (21*p.val+s.val)).testBit y.val=true ↔ pattern p.val s.val y.val) := by
  decide +kernel

private theorem table_bound : ∀ (p : Fin 4) (s : Fin 21), holes (21*p.val+s.val)<2^15 := by
  decide +kernel

theorem holes_bound {p : Nat} (hp : p<4) (k : Nat) : holes (phase p k)<2^15 :=
  table_bound ⟨p,hp⟩ ⟨stage k,stage_lt k⟩

theorem pattern_bit {p : Nat} (hp : p<4) (k y : Nat) (hy : y<15) :
    (holes (phase p k)).testBit y=true ↔ pattern p k y := by
  have entry := phase_table ⟨p,hp⟩ ⟨stage k,stage_lt k⟩ ⟨y,hy⟩
  change (holes (phase p k)).testBit y=true ↔ pattern p (stage k) y at entry
  rw [entry]
  by_cases initial : k<15
  · simp [stage,initial]
  · unfold pattern
    simp only [stage,if_neg initial]
    omega

theorem contains_prefix {d modulus p limit : Nat} (buckets : Buckets) (front : Nat→Nat)
    (pos : 0<modulus) (hp : p<4)
    (cert : ∀ b<modulus, (buckets b).all (validEntry d modulus buckets)=true)
    (origin : (labels buckets modulus (front 0)).testBit (phase p 0)=true)
    (step : ∀ k<limit, front (k+1)∈PentominoRowScan.successors d (front k) (holes (phase p k))) :
    (labels buckets modulus (front limit)).testBit (phase p limit)=true := by
  have induction_step : ∀ k≤limit, (labels buckets modulus (front k)).testBit (phase p k)=true := by
    intro k
    induction k with
    | zero => exact fun _ => origin
    | succ k ih =>
      intro hk
      rw [←step_phase p k]
      exact closed_step buckets pos (phase_lt hp k) cert (ih (by omega)) (step k (by omega))
  exact induction_step limit (Nat.le_refl _)

def transposeType (p : Nat) := if p%2=0 then p+1 else p-1

theorem no_perpendicular {p q t r : Nat} (hp : p<4)
    (edge : allowed r p q=true) (cross : allowed r (transposeType p) t=true) : False := by
  have e : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  rcases e with h|h|h|h <;> subst p <;>
    by_cases a : r=0 <;> by_cases b : r=4 <;> simp_all [allowed,transposeType]

end PentominoOrdinaryFrontier
#print axioms PentominoOrdinaryFrontier.pattern_bit
#print axioms PentominoOrdinaryFrontier.contains_prefix
#print axioms PentominoOrdinaryFrontier.no_perpendicular
