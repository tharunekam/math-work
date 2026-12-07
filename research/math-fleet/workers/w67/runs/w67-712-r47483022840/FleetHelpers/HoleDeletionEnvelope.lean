import FleetHelpers.ElevenHoleTransfer

namespace FleetHelpers.HoleDeletionEnvelope
open Finset FleetHelpers.ElevenHoleTransfer

variable {V : Type*} [DecidableEq V]

/-- Upper bounds for a signed difference survive deletion even if the difference is negative. -/
theorem count_bound (edges holes : Finset (Finset V)) (S : Finset V) (M t : ℕ)
    (ue : ∀ e ∈ edges, e.card=3) (uh : ∀ e ∈ holes, e.card=3)
    (cap : ∀ x ∈ S, (induced edges (S.erase x)).card ≤ M+t*(induced holes (S.erase x)).card) :
    (induced edges S).card*(S.card-3) ≤ S.card*M+t*((induced holes S).card*(S.card-3)) := by
  classical
  rw [← deletion_sum edges S ue, ← deletion_sum holes S uh]
  calc
    _ ≤ ∑ x ∈ S, (M+t*(induced holes (S.erase x)).card) := sum_le_sum cap
    _ = _ := by simp only [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]

def envelope (edges holes : Finset (Finset V)) (ambient : Finset V) (n t M : ℕ) : Prop :=
  ∀ S ⊆ ambient, S.card=n → (induced edges S).card ≤ M+t*(induced holes S).card

theorem advance {edges holes : Finset (Finset V)} {ambient : Finset V} {n t M N : ℕ}
    (ue : ∀ e ∈ edges, e.card=3) (uh : ∀ e ∈ holes, e.card=3)
    (old : envelope edges holes ambient n t M)
    (arith : ∀ e h : ℕ, e*(n+1-3) ≤ (n+1)*M+t*(h*(n+1-3)) → e ≤ N+t*h) :
    envelope edges holes ambient (n+1) t N := by
  intro S sub card
  have localCap (x : V) (hx : x ∈ S) :
      (induced edges (S.erase x)).card ≤ M+t*(induced holes (S.erase x)).card :=
    old (S.erase x) ((erase_subset x S).trans sub) (by rw [card_erase_of_mem hx,card]; omega)
  have h := count_bound edges holes S M t ue uh localCap
  rw [card] at h
  exact arith _ _ h

theorem from_nine {edges holes : Finset (Finset V)} {ambient : Finset V}
    (ue : ∀ e ∈ edges, e.card=3) (uh : ∀ e ∈ holes, e.card=3)
    (nine : envelope edges holes ambient 9 2 48) :
    envelope edges holes ambient 17 2 380 := by
  have h10 : envelope edges holes ambient 10 2 68 := advance ue uh nine (by intro e h; omega)
  have h11 : envelope edges holes ambient 11 2 93 := advance ue uh h10 (by intro e h; omega)
  have h12 : envelope edges holes ambient 12 2 124 := advance ue uh h11 (by intro e h; omega)
  have h13 : envelope edges holes ambient 13 2 161 := advance ue uh h12 (by intro e h; omega)
  have h14 : envelope edges holes ambient 14 2 204 := advance ue uh h13 (by intro e h; omega)
  have h15 : envelope edges holes ambient 15 2 255 := advance ue uh h14 (by intro e h; omega)
  have h16 : envelope edges holes ambient 16 2 313 := advance ue uh h15 (by intro e h; omega)
  exact advance ue uh h16 (by intro e h; omega)

theorem twelve_holes {edges holes : Finset (Finset V)} {S : Finset V}
    (ue : ∀ e ∈ edges, e.card=3) (uh : ∀ e ∈ holes, e.card=3)
    (nine : envelope edges holes S 9 2 48) (size : S.card=17)
    (ordinary : (induced edges S).card=404) : 12 ≤ (induced holes S).card := by
  have cap := from_nine ue uh nine S (Subset.rfl) size
  omega


theorem from_eleven {edges holes : Finset (Finset V)} {ambient : Finset V}
    (ue : ∀ e ∈ edges, e.card=3) (uh : ∀ e ∈ holes, e.card=3)
    (eleven : envelope edges holes ambient 11 1 95) :
    envelope edges holes ambient 17 1 384 := by
  have h12 : envelope edges holes ambient 12 1 126 := advance ue uh eleven (by intro e h; omega)
  have h13 : envelope edges holes ambient 13 1 163 := advance ue uh h12 (by intro e h; omega)
  have h14 : envelope edges holes ambient 14 1 207 := advance ue uh h13 (by intro e h; omega)
  have h15 : envelope edges holes ambient 15 1 258 := advance ue uh h14 (by intro e h; omega)
  have h16 : envelope edges holes ambient 16 1 317 := advance ue uh h15 (by intro e h; omega)
  exact advance ue uh h16 (by intro e h; omega)

theorem twenty_holes {edges holes : Finset (Finset V)} {S : Finset V}
    (ue : ∀ e ∈ edges, e.card=3) (uh : ∀ e ∈ holes, e.card=3)
    (eleven : envelope edges holes S 11 1 95) (size : S.card=17)
    (ordinary : (induced edges S).card=404) : 20 ≤ (induced holes S).card := by
  have h := from_eleven ue uh eleven S (Subset.rfl) size
  omega

end FleetHelpers.HoleDeletionEnvelope
