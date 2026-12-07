import FleetHelpers.HoleDeletionEnvelope
import FleetHelpers.SignedPrecision

namespace FleetHelpers.SignedCliqueEnvelope
open Finset FleetHelpers.HoleDeletionEnvelope FleetHelpers.SignedPolynomials FleetHelpers.SignedSeries
open FleetHelpers.ElevenHoleTransfer

variable {V : Type*} [DecidableEq V] {edges holes : Finset (Finset V)} {ambient : Finset V}

/-- Apply the all-order cubic recurrence to actual 3-uniform edge and hole families. -/
theorem block (ue : ∀ e ∈ edges, e.card=3) (uh : ∀ e ∈ holes, e.card=3)
    (base : envelope edges holes ambient 12 1 124)
    (t r : ℕ) (hr : r < 18) :
    envelope edges holes ambient (12+18*t+r) 1 (ev t (budget r)) := by
  have segment (k : ℕ) (start : envelope edges holes ambient (12+18*k) 1 (ev k (budget 0))) :
      ∀ j : ℕ, j ≤ 18 → envelope edges holes ambient (12+18*k+j) 1 (ev k (budget j)) := by
    intro j
    induction j with
    | zero => intro _; exact start
    | succ j ih =>
      intro hj
      apply advance ue uh (ih (by omega))
      intro e h cap
      simp only [Nat.one_mul] at cap ⊢
      apply signed_step k j e h (by omega)
      rw [show 12+18*k+j+1-3=10+18*k+j by omega,
        show 12+18*k+j+1=13+18*k+j by omega] at cap
      simpa only [Nat.mul_comm e (10+18*k+j), Nat.mul_comm h (10+18*k+j)] using cap
  have starts : ∀ k : ℕ, envelope edges holes ambient (12+18*k) 1 (ev k (budget 0)) := by
    intro k
    induction k with
    | zero => exact base
    | succ k ih =>
      have prev := segment k ih 18 (by decide)
      rw [boundary] at prev
      rw [show 12+18*(k+1) = 12+18*k+18 by omega]
      exact prev
  exact segment t (starts t) r (by omega)

/-- Signed counts can be negative; this inequality retains both counts as natural numbers. -/
theorem finite (ue : ∀ e ∈ edges, e.card=3) (uh : ∀ e ∈ holes, e.card=3)
    (base : envelope edges holes ambient 12 1 124)
    (S : Finset V) (inside : S ⊆ ambient) (size : 12 ≤ S.card) :
    54*(induced edges S).card ≤
      5*(S.card*((S.card-1)*(S.card-2)))+8*S.card+10+54*(induced holes S).card := by
  let t := (S.card-12)/18
  let r := (S.card-12)%18
  have hr : r < 18 := by dsimp [r]; omega
  have idx : 12+18*t+r=S.card := by dsimp [t,r]; omega
  have u := block ue uh base t r hr S inside idx.symm
  have a := cubic t r hr
  rw [idx, show 11+18*t+r=S.card-1 by omega, show 10+18*t+r=S.card-2 by omega] at a
  simp only [Nat.one_mul] at u
  omega

#print axioms finite
end FleetHelpers.SignedCliqueEnvelope
