import Mathlib

namespace Erdos39.CyclicWindow

variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

/-- The left translate of the window B. -/
def shifted (t : G) (B : Finset G) : Finset G :=
  B.image (fun b => t + b)

private theorem indicator_sum {α : Type*} [DecidableEq α] (S : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (∑ x ∈ S, if P x then 1 else 0) = (S.filter P).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hn : x ∉ S.filter P := by simp [hx]
    by_cases hp : P x <;>
      simp [Finset.filter_insert, hx, hn, hp, ih, Nat.add_comm]

private theorem intersection_count (A B : Finset G) (t : G) :
    (A ∩ shifted t B).card = (B.filter (fun b => t + b ∈ A)).card := by
  let good := B.filter (fun b => t + b ∈ A)
  have he : good.image (fun b => t + b) = A ∩ shifted t B := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, h, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hb, hu⟩ := Finset.mem_filter.mp h
      exact Finset.mem_inter.mpr ⟨hu, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩
    · intro hz
      obtain ⟨ha, hz'⟩ := Finset.mem_inter.mp hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz'
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ha⟩, rfl⟩
  rw [← he]
  exact Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)

private theorem shifts_for_point (A : Finset G) (b : G) :
    (∑ t : G, if t + b ∈ A then 1 else 0) = A.card := by
  have he : (Finset.univ.filter (fun t : G => t + b ∈ A)) =
      A.image (fun a => a - b) := by
    ext t
    constructor
    · intro ht
      exact Finset.mem_image.mpr
        ⟨t + b, (Finset.mem_filter.mp ht).2, by simp⟩
    · intro ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using ha⟩
  rw [indicator_sum, he]
  apply Finset.card_image_of_injective
  intro x y h
  simpa only [sub_add_cancel] using congrArg (fun z => z + b) h

/-- The total incidence count is one per ordered pair of marks. -/
theorem sum_intersections (A B : Finset G) :
    (∑ t : G, (A ∩ shifted t B).card) = A.card * B.card := by
  calc
    (∑ t : G, (A ∩ shifted t B).card) =
        ∑ t : G, ∑ b ∈ B, if t + b ∈ A then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [intersection_count, indicator_sum]
    _ = ∑ b ∈ B, ∑ t : G, if t + b ∈ A then 1 else 0 := Finset.sum_comm
    _ = A.card * B.card := by
      simp only [shifts_for_point, Finset.sum_const, nsmul_eq_mul, Nat.mul_comm B.card A.card]

/-- Pigeonhole lower bound for a translated window in any finite group in
additive notation. No commutativity assumption is needed. -/
theorem exists_large_translate (A B : Finset G) :
    ∃ t : G, A.card * B.card ≤ Fintype.card G * (A ∩ shifted t B).card := by
  classical
  obtain ⟨t, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset G)
    (fun s => (A ∩ shifted s B).card) Finset.univ_nonempty
  refine ⟨t, ?_⟩
  calc
    A.card * B.card = ∑ s : G, (A ∩ shifted s B).card := (sum_intersections A B).symm
    _ ≤ ∑ _s : G, (A ∩ shifted t B).card := Finset.sum_le_sum (fun s hs => hmax s hs)
    _ = Fintype.card G * (A ∩ shifted t B).card := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The ceiling form, valid also for empty sets and for modulus one. -/
theorem zmod_window_ceil (m : ℕ) [NeZero m] (A B : Finset (ZMod m)) :
    ∃ t : ZMod m, (A.card * B.card + m - 1) / m ≤ (A ∩ shifted t B).card := by
  obtain ⟨t, ht⟩ := exists_large_translate A B
  rw [ZMod.card] at ht
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨t, ?_⟩
  have hlt : (A.card * B.card + m - 1) / m < (A ∩ shifted t B).card + 1 := by
    apply (Nat.div_lt_iff_lt_mul hm).2
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (A ∩ shifted t B).card m]
    omega
  omega

/-- The residues represented by 0 through b-1, without materializing an
ambient interval in a linear ordering of the cyclic group. -/
def initialWindow (m b : ℕ) [NeZero m] : Finset (ZMod m) :=
  Finset.univ.image (fun x : Fin b => (x.val : ZMod m))

theorem initialWindow_card {m b : ℕ} [NeZero m] (hb : b ≤ m) :
    (initialWindow m b).card = b := by
  have hinj : Function.Injective (fun x : Fin b => (x.val : ZMod m)) := by
    intro x y h
    apply Fin.ext
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (x.isLt.trans_le hb),
      ZMod.val_natCast_of_lt (y.isLt.trans_le hb)] using hv
  unfold initialWindow
  rw [Finset.card_image_of_injective _ hinj]
  simp

/-- Some b consecutive cyclic residues capture at least the rounded-up mean. -/
theorem exists_cyclic_arc (m b : ℕ) [NeZero m] (hb : b ≤ m) (A : Finset (ZMod m)) :
    ∃ t : ZMod m, (A.card * b + m - 1) / m ≤ (A ∩ shifted t (initialWindow m b)).card := by
  simpa only [initialWindow_card hb] using zmod_window_ceil m A (initialWindow m b)

end Erdos39.CyclicWindow
