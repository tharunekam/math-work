import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card

namespace A187142Stream

open GenContFract

theorem stream_of_steps (v : ℝ) (f : ℕ → IntFractPair ℝ)
    (h0 : f 0 = IntFractPair.of v)
    (hnz : ∀ n, (f n).fr ≠ 0)
    (hstep : ∀ n, IntFractPair.of (f n).fr⁻¹ = f (n + 1)) :
    ∀ n, IntFractPair.stream v n = some (f n) := by
  intro n
  induction n with
  | zero => simpa [h0] using IntFractPair.stream_zero v
  | succ n ih =>
    simpa only [hstep n] using IntFractPair.stream_succ_of_some ih (hnz n)

theorem tail_of_steps (v : ℝ) (f : ℕ → IntFractPair ℝ)
    (h0 : f 0 = IntFractPair.of v)
    (hnz : ∀ n, (f n).fr ≠ 0)
    (hstep : ∀ n, IntFractPair.of (f n).fr⁻¹ = f (n + 1)) (n : ℕ) :
    (GenContFract.of v).s.get? n = some ⟨1, (f (n + 1)).b⟩ := by
  exact get?_of_eq_some_of_succ_get?_intFractPair_stream
    (stream_of_steps v f h0 hnz hstep (n + 1))

def terms (v : ℝ) : Set ℝ :=
  insert (GenContFract.of v).h
    {b | ∃ i p, (GenContFract.of v).s.get? i = some p ∧ p.b = b}

theorem terms_eq_of_tail (v : ℝ) (qs : ℕ → ℤ)
    (h : ∀ n, (GenContFract.of v).s.get? n = some ⟨1, qs n⟩) :
    terms v = insert (⌊v⌋ : ℝ) (Set.range (fun n => (qs n : ℝ))) := by
  ext x
  simp only [terms, GenContFract.of_h_eq_floor, Set.mem_insert_iff, Set.mem_setOf_eq,
    Set.mem_range]
  constructor
  · rintro (hx | ⟨i, p, hp, hpx⟩)
    · exact Or.inl hx
    · right
      rw [h i] at hp
      cases Option.some.inj hp
      exact ⟨i, hpx⟩
  · rintro (hx | ⟨i, hi⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨i, ⟨1, qs i⟩, h i, hi⟩

theorem range_mod (L : ℕ) (hL : 0 < L) (f : Fin L → ℝ) :
    Set.range (fun n : ℕ => f ⟨n % L, Nat.mod_lt n hL⟩) = Set.range f := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n % L, Nat.mod_lt n hL⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i.val, ?_⟩
    exact congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))

theorem terms_ncard_of_nat_set (v : ℝ) (s : Finset ℕ)
    (h : terms v = (fun n : ℕ => (n : ℝ)) '' (s : Set ℕ)) :
    (terms v).ncard = s.card := by
  rw [h, Set.ncard_image_of_injective]
  · exact Set.ncard_coe_finset s
  · exact Nat.cast_injective

theorem tail_of_cycle (v : ℝ) (L : ℕ) (hL : 0 < L)
    (c : Fin L → IntFractPair ℝ)
    (hstart : IntFractPair.stream v 1 = some (c ⟨0, hL⟩))
    (hnz : ∀ i, (c i).fr ≠ 0)
    (hstep : ∀ i, IntFractPair.of (c i).fr⁻¹ =
      c ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) :
    ∀ n, (GenContFract.of v).s.get? n =
      some ⟨1, (c ⟨n % L, Nat.mod_lt _ hL⟩).b⟩ := by
  have hs : ∀ n, IntFractPair.stream v (n + 1) =
      some (c ⟨n % L, Nat.mod_lt _ hL⟩) := by
    intro n
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      have hn := IntFractPair.stream_succ_of_some ih (hnz ⟨n % L, Nat.mod_lt _ hL⟩)
      rw [hstep] at hn
      simpa only [Nat.mod_add_mod, Nat.succ_eq_add_one] using hn
  intro n
  exact get?_of_eq_some_of_succ_get?_intFractPair_stream (hs n)

theorem terms_ncard_of_cycle (v : ℝ) (a L : ℕ) (hL : 0 < L)
    (q : Fin L → ℕ) (hhead : (GenContFract.of v).h = (a : ℝ))
    (htail : ∀ n, (GenContFract.of v).s.get? n =
      some ⟨1, (q ⟨n % L, Nat.mod_lt _ hL⟩ : ℝ)⟩) :
    (terms v).ncard = (insert a (Finset.univ.image q)).card := by
  apply terms_ncard_of_nat_set
  have hterms := terms_eq_of_tail v
    (fun n => (q ⟨n % L, Nat.mod_lt _ hL⟩ : ℤ)) (by simpa using htail)
  rw [← GenContFract.of_h_eq_floor, hhead] at hterms
  simp only [Int.cast_natCast] at hterms
  rw [range_mod L hL (fun i => (q i : ℝ))] at hterms
  rw [hterms]
  simp only [Finset.coe_insert, Set.image_insert_eq, Finset.coe_image,
    Finset.coe_univ, Set.image_univ]
  exact congrArg (insert (a : ℝ)) (Set.range_comp' (fun n : ℕ => (n : ℝ)) q)

end A187142Stream
