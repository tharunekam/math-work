import SuffixTriangleLift

namespace W9061561.DifferenceSuffix

open W9061561.SuffixTriangleLift

/-- Least significant first, matching the registered decimal definition. -/
def value : List (Fin 10) → ℕ
  | [] => 0
  | a :: rest => 10 * value rest + a.val

def edge (a b : Fin 10) : ℕ := ((a.val : ℤ) - (b.val : ℤ)).natAbs

def edgesFrom (a : Fin 10) : List (Fin 10) → List ℕ
  | [] => []
  | b :: rest => edge a b :: edgesFrom b rest

def mirror (a : Fin 10) : Fin 10 := ⟨9 - a.val, by have := a.isLt; omega⟩

private theorem edge_mirror (a b : Fin 10) : edge (mirror a) (mirror b) = edge a b := by
  have ha := a.isLt
  have hb := b.isLt
  change (((9 - a.val : ℕ) : ℤ) - ((9 - b.val : ℕ) : ℤ)).natAbs =
    ((a.val : ℤ) - (b.val : ℤ)).natAbs
  rw [show (((9 - a.val : ℕ) : ℤ) - ((9 - b.val : ℕ) : ℤ)) =
    -((a.val : ℤ) - (b.val : ℤ)) by omega, Int.natAbs_neg]

theorem reflected_edges (a : Fin 10) (ds : List (Fin 10)) :
    edgesFrom (mirror a) (ds.map mirror) = edgesFrom a ds := by
  induction ds generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, edgesFrom, edge_mirror, ih]

def Progression (a : Fin 10) (ds : List (Fin 10)) : Prop :=
  ∃ x : ℤ, ∀ t : ℤ, ∃ e : ℤ,
    f (x + (10 : ℤ) ^ (ds.length + 1) * t) =
      (value (a :: ds) : ℤ) + 10 ^ (ds.length + 1) * e

private theorem good_progression (a : Fin 10) (ds : List (Fin 10)) (hd : GoodDigit a.val) :
    Progression a ds := by
  unfold Progression
  have hval : (value (a :: ds) : ℤ) = 10 * (value ds : ℤ) + (a.val : ℤ) := by
    simp [value]
  rw [hval]
  exact triangular_suffix_progression (value ds) a.val hd ds.length

/-- A legal walk ending outside 2 and 7 gives a whole class of triangular suffixes. -/
theorem walk_lifts (a : Fin 10) (ds : List (Fin 10)) (h2 : a.val ≠ 2) (h7 : a.val ≠ 7) :
    ∃ b : Fin 10, ∃ words : List (Fin 10), words.length = ds.length ∧
      edgesFrom b words = edgesFrom a ds ∧ Progression b words := by
  obtain ha | hb := mirror_good a.val a.isLt h2 h7
  · exact ⟨a, ds, rfl, rfl, good_progression a ds ha⟩
  · exact ⟨mirror a, ds.map mirror, by simp, reflected_edges a ds,
      good_progression (mirror a) (ds.map mirror) hb⟩

private theorem not_two_mod_five (b t : ℤ) (ht : f b = 5 * t + 2) : False := by
  let q := b / 5
  let r := b % 5
  have hsmall : 0 ≤ r ∧ r < 5 := by dsimp [r]; omega
  have hsplit : b = 5 * q + r := by dsimp [q, r]; omega
  have eqn : f b = 5 * (10 * q ^ 2 + 4 * q * r + q) + (2 * r ^ 2 + r) := by
    calc
      f b = f (5 * q + r) := congrArg f hsplit
      _ = _ := by unfold f; ring
  let v := t - (10 * q ^ 2 + 4 * q * r + q)
  have wrong : 2 * r ^ 2 + r = 5 * v + 2 := by
    dsimp [v]
    linarith only [eqn, ht]
  obtain rr | rr | rr | rr | rr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  all_goals rw [rr] at wrong
  all_goals norm_num at wrong
  all_goals omega

theorem no_bad_ending (a : Fin 10) (ds : List (Fin 10)) (h : Progression a ds) :
    a.val ≠ 2 ∧ a.val ≠ 7 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨e, he⟩ := hx 0
  have hv : (value (a :: ds) : ℤ) = 10 * (value ds : ℤ) + (a.val : ℤ) := by
    simp [value]
  simp only [mul_zero, add_zero, hv, pow_succ] at he
  constructor
  · intro ha
    rw [ha] at he
    apply not_two_mod_five x (2 * (value ds : ℤ) + 2 * 10 ^ ds.length * e)
    push_cast at he
    calc
      f x = _ := he
      _ = _ := by ring
  · intro ha
    rw [ha] at he
    apply not_two_mod_five x (2 * (value ds : ℤ) + 2 * 10 ^ ds.length * e + 1)
    push_cast at he
    calc
      f x = _ := he
      _ = _ := by ring

/-- The exact class of all finite adjacent-difference words allowed at the terminal end. -/
theorem suffix_iff (w : List ℕ) :
    (∃ a : Fin 10, ∃ ds : List (Fin 10), edgesFrom a ds = w ∧ Progression a ds) ↔
    ∃ a : Fin 10, ∃ ds : List (Fin 10), edgesFrom a ds = w ∧ a.val ≠ 2 ∧ a.val ≠ 7 := by
  constructor
  · rintro ⟨a, ds, hw, h⟩
    exact ⟨a, ds, hw, no_bad_ending a ds h⟩
  · rintro ⟨a, ds, hw, h2, h7⟩
    obtain ⟨b, rest, _, hrest, h⟩ := walk_lifts a ds h2 h7
    exact ⟨b, rest, hrest.trans hw, h⟩

private theorem next_digit (s : ℕ) (hs : s = 1 ∨ s = 3) (a : Fin 10) :
    (∃ b : Fin 10, GoodDigit b.val ∧ edge b a = s) ∨
    (∃ b : Fin 10, GoodDigit b.val ∧ edge b (mirror a) = s) := by
  rcases hs with rfl | rfl
  · revert a
    unfold GoodDigit edge mirror
    decide
  · revert a
    unfold GoodDigit edge mirror
    decide

/-- Append least-significant output digit 1 or 3 to *any* physically realizable word. -/
theorem universal_extension (s : ℕ) (hs : s = 1 ∨ s = 3) (a : Fin 10)
    (ds : List (Fin 10)) :
    ∃ b : Fin 10, ∃ words : List (Fin 10), words.length = ds.length + 1 ∧
      edgesFrom b words = s :: edgesFrom a ds ∧ Progression b words := by
  obtain ⟨b, hg, he⟩ | ⟨b, hg, he⟩ := next_digit s hs a
  · exact ⟨b, a :: ds, rfl, by simp only [edgesFrom, he], good_progression b (a :: ds) hg⟩
  · exact ⟨b, mirror a :: ds.map mirror, by simp,
      by simp only [edgesFrom, he, reflected_edges], good_progression b _ hg⟩

end W9061561.DifferenceSuffix
