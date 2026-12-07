import Mathlib

namespace Erdos203Work.PencilCount

/-- The vertical direction is `none`. All other directions have a finite slope. -/
def rayPoint {K : Type*} [Field K] (d : Option K) (u : K) : K × K :=
  match d with
  | none => (0, u)
  | some s => (u, s * u)

theorem ray_ne_origin {K : Type*} [Field K] (d : Option K) {u : K} (hu : u ≠ 0) :
    rayPoint d u ≠ (0, 0) := by
  intro h
  cases d with
  | none => exact hu (congrArg Prod.snd h)
  | some s => exact hu (congrArg Prod.fst h)

theorem direction_parameter_unique {K : Type*} [Field K] (d e : Option K)
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (h : rayPoint d u = rayPoint e v) :
    d = e ∧ u = v := by
  cases d with
  | none =>
    cases e with
    | none => exact ⟨rfl, congrArg Prod.snd h⟩
    | some t => exact (hv (congrArg Prod.fst h).symm).elim
  | some s =>
    cases e with
    | none => exact (hu (congrArg Prod.fst h)).elim
    | some t =>
      have huv : u = v := congrArg Prod.fst h
      subst v
      have hmul : s * u = t * u := congrArg Prod.snd h
      have hzero := congrArg (fun a : K => a * u⁻¹) hmul
      have hst : s = t := by simpa [mul_assoc, hu] using hzero
      exact ⟨congrArg some hst, rfl⟩

/-- The single extra input `none` indexes the common center. -/
def pencilPoint {K : Type*} [Field K] (S : Finset (Option K)) :
    Option (S × {u : K // u ≠ 0}) → K × K
  | none => (0, 0)
  | some (d, u) => rayPoint d.val u.val

theorem pencilPoint_injective {K : Type*} [Field K] (S : Finset (Option K)) :
    Function.Injective (pencilPoint S) := by
  rintro (_ | ⟨d, u⟩) (_ | ⟨e, v⟩) h
  · rfl
  · exact (ray_ne_origin e.val v.property h.symm).elim
  · exact (ray_ne_origin d.val u.property h).elim
  · obtain ⟨he, hv⟩ :=
      direction_parameter_unique d.val e.val u.property v.property h
    apply congrArg some
    exact Prod.ext (Subtype.ext he) (Subtype.ext hv)

/-- All selected lines through `center`, together with the center even when `S` is empty. -/
noncomputable def pencil {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (center : K × K) : Finset (K × K) :=
  Finset.univ.image (fun i => center + pencilPoint S i)

/-- A pencil with `s` selected directions has precisely `1 + s * (q-1)` points. -/
theorem card_pencil {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) (center : K × K) :
    (pencil S center).card = 1 + S.card * (Fintype.card K - 1) := by
  classical
  have inj : Function.Injective (fun i => center + pencilPoint S i) := by
    intro i j h
    exact pencilPoint_injective S (add_left_cancel h)
  have hn : Fintype.card {u : K // u ≠ 0} = Fintype.card K - 1 := by
    rw [Fintype.card_subtype_compl (fun u : K => u = 0)]
    simp
  rw [pencil, Finset.card_image_of_injective _ inj, Finset.card_univ,
    Fintype.card_option, Fintype.card_prod]
  simp [hn, Nat.add_comm]

end Erdos203Work.PencilCount
