import W51WallExtremalTree
import W51EvenWall60Exact
import W51EvenWallR2

/-! A row reached by any finite forced evolution cannot be one of the
four extremal width-60 starts. This sharpens the phase-shifted bound
without a second large finite enumeration. -/
namespace W51.WallSecondPhase

open W51.ForcedHalf W51.WallExtremalTree W51.EvenWall60Blocks
open W51.EvenWall60Calibration W51.EvenWall60Exact W51.EvenWallR2

private theorem seed_leaf : ∀ a : Fin 4,
    seed a.val=leaf (5+2*(a.val%2)+8*(a.val/2)) := by decide +kernel

/-- Every width-60 physical zero-wall start with any finite forced
predecessor has an even white observation by time 112. -/
theorem successor_deadline (all : Chunks 0 4096) {w X Y}
    (ex : Evolves w X) (ey : Evolves (fun _ => false) Y)
    (finiteX : ∃ K, ∀ j, K≤j → X 0 j=false) (link : ∀ j, X 1 j=Y 0 j)
    (finiteY : ∀ j, 60≤j → Y 0 j=false) : ∃ t, t≤112 ∧ t%2=0 ∧ Y t 0=false := by
  apply Classical.byContradiction
  intro no
  have black (t : Nat) (ht : t<113) (he : t%2=0) : Y t 0=true := by
    cases h : Y t 0 with
    | false => exact False.elim (no ⟨t,by omega,he,h⟩)
    | true => rfl
  obtain ⟨a,ha⟩ := (extremals all ey finiteY).mp black
  let b : Fin 16 := ⟨5+2*(a.val%2)+8*(a.val/2),by have lim := a.isLt; omega⟩
  apply leaf_unreachable ex 0 b finiteX
  intro j
  rw [link,ha,seed_leaf a]

/-- The odd phase of the isolated period-two R2 law therefore has a
witness by 113 from an arbitrary width-59 start. -/
theorem odd_witness (all : Chunks 0 4096) {w X} (ex : Evolves w X)
    (finite : ∀ j, 59≤j → X 0 j=false)
    (odd : ∀ t, t≤113 → t%2=1 → w t=true)
    (isolated : ∀ t, w t=true → w (t+1)=false) :
    ∃ t, t≤113 ∧ w t=true ∧ X t 0=w (t+1) := by
  apply Classical.byContradiction
  intro no
  let Z := fun t j => X (1+t) j
  have ez : Evolves (fun t => w (1+t)) Z := by
    constructor
    · intro t
      simpa only [Z,Nat.add_assoc] using ex.1 (1+t)
    · intro t j
      simpa only [Z,Nat.add_assoc] using ex.2 (1+t) j
  let Y := simulate (fun _ => false) (Z 0)
  have finiteY (j : Nat) (hj : 60≤j) : Y 0 j=false := by
    obtain ⟨k,rfl⟩ : ∃ k, j=k+1 := ⟨j-1,by omega⟩
    change X (0+1) (k+1)=false
    rw [ex.2,finite (k+2) (by omega),finite (k+1) (by omega),finite k (by omega)] <;> rfl
  have active (t : Nat) (ht : t≤113) (hb : w t=true) : X t 0=true := by
    cases h : X t 0 with
    | false => exact False.elim (no ⟨t,ht,hb,h.trans (isolated t hb).symm⟩)
    | true => rfl
  obtain ⟨t,ht,he,white⟩ := successor_deadline all ex (simulate_evolves (fun _ => false) (Z 0))
    ⟨59,finite⟩ (fun _ => rfl) finiteY
  have equality := erase_until ez 112
    (fun i hi hb => active (1+i) (by omega) hb) t 0 ht
  change Y t 0=Z t 0 at equality
  change Y t 0=false at white
  rw [equality] at white
  change X (1+t) 0=false at white
  rw [active (1+t) (by omega) (odd (1+t) (by omega) (by omega))] at white
  contradiction

#print axioms successor_deadline
#print axioms odd_witness
end W51.WallSecondPhase
