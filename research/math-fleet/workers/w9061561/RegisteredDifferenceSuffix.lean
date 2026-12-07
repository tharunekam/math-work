import DifferenceSuffix
import OMAStatements.S_oeis_a087597

namespace W9061561.RegisteredDifferenceSuffix

open W9061561.SuffixTriangleLift W9061561.DifferenceSuffix OMA.S_oeis_a087597

private theorem natural_progression (a : Fin 10) (ds : List (Fin 10)) (h : Progression a ds)
    (K : ℕ) : ∃ n t : ℕ, K ≤ n ∧ 0 < t ∧
      2 * n ^ 2 + n = value (a :: ds) + 10 ^ (ds.length + 1) * t := by
  obtain ⟨x, hx⟩ := h
  let P : ℤ := 10 ^ (ds.length + 1)
  let A : ℤ := value (a :: ds)
  let B : ℤ := A + (K : ℤ) + P
  let j : ℤ := max 0 (-x) + B
  let y : ℤ := x + P * j
  have hp0 : 0 < P := by dsimp [P]; positivity
  have ha0 : 0 ≤ A := by dsimp [A]; positivity
  have hk0 : 0 ≤ (K : ℤ) := by positivity
  have hmax := le_max_right (0 : ℤ) (-x)
  have hm0 := le_max_left (0 : ℤ) (-x)
  have hj : 0 ≤ j := by dsimp [j, B]; omega
  have hs : j ≤ P * j := by
    have hp : 0 ≤ P - 1 := by omega
    nlinarith only [mul_nonneg hp hj]
  have hjlower : B - x ≤ j := by
    dsimp only [j]
    omega
  have hlarge : B ≤ y := by
    change B ≤ x + P * j
    omega
  have hy : 0 ≤ y := by dsimp [B] at hlarge; omega
  obtain ⟨e, he⟩ := hx j
  change f y = A + P * e at he
  have hfy : y ≤ f y := by unfold f; nlinarith only [sq_nonneg y]
  have hepos : 0 < e := by
    by_contra! hle
    have hprod := mul_nonpos_of_nonneg_of_nonpos hp0.le hle
    dsimp [B] at hlarge
    omega
  have cy : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy
  have ce : (e.toNat : ℤ) = e := Int.toNat_of_nonneg hepos.le
  refine ⟨y.toNat, e.toNat, ?_, ?_, ?_⟩
  · have : (K : ℤ) ≤ (y.toNat : ℤ) := by rw [cy]; dsimp [B] at hlarge; omega
    exact_mod_cast this
  · have : (0 : ℤ) < (e.toNat : ℤ) := by rwa [ce]
    exact_mod_cast this
  · have eqn : 2 * (y.toNat : ℤ) ^ 2 + (y.toNat : ℤ) =
        (value (a :: ds) : ℤ) + (10 : ℤ) ^ (ds.length + 1) * (e.toNat : ℤ) := by
      rw [cy, ce]
      exact he
    exact_mod_cast eqn

private theorem digit_suffix (ds : List (Fin 10)) (n : ℕ) (hn : 0 < n) :
    Nat.digits 10 (value ds + 10 ^ ds.length * n) = ds.map Fin.val ++ Nat.digits 10 n := by
  induction ds with
  | nil => simp [value]
  | cons a ds ih =>
    let q := value ds + 10 ^ ds.length * n
    have hq : 0 < q := by dsimp [q]; positivity
    have ha : value (a :: ds) + 10 ^ (a :: ds).length * n = a.val + 10 * q := by
      simp only [value, List.length_cons, pow_succ]
      dsimp [q]
      ring
    rw [ha, Nat.digits_add 10 (by decide) a.val q a.isLt (Or.inr hq.ne')]
    exact congrArg (fun l : List ℕ => a.val :: l) ih

private theorem zip_edges (a : Fin 10) (ds : List (Fin 10)) (high : List ℕ) :
    ∃ tail : List ℕ,
      let all := (a :: ds).map Fin.val ++ high
      List.zipWith (fun i j => ((i : ℤ) - (j : ℤ)).natAbs) all all.tail =
        edgesFrom a ds ++ tail := by
  induction ds generalizing a with
  | nil => exact ⟨_, rfl⟩
  | cons b bs ih =>
    obtain ⟨tail, ht⟩ := ih b
    exact ⟨tail, congrArg (fun l : List ℕ => edge a b :: l) ht⟩

private theorem edges_length (a : Fin 10) (ds : List (Fin 10)) :
    (edgesFrom a ds).length = ds.length := by
  induction ds generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [edgesFrom, List.length_cons, ih]

/-- A genuine arbitrarily large triangular input whose registered adjacent-difference
function agrees with the entire requested finite word modulo the exact decimal power. -/
theorem registered_suffix (a : Fin 10) (ds : List (Fin 10)) (h : Progression a ds) (K : ℕ) :
    ∃ n : ℕ, K ≤ n ∧ IsTriangular (2 * n ^ 2 + n) ∧
      a040115 (2 * n ^ 2 + n) % 10 ^ ds.length =
        Nat.ofDigits 10 (edgesFrom a ds) % 10 ^ ds.length := by
  obtain ⟨n, t, hn, ht, he⟩ := natural_progression a ds h K
  have hd : Nat.digits 10 (2 * n ^ 2 + n) =
      (a :: ds).map Fin.val ++ Nat.digits 10 t := by
    rw [he]
    exact digit_suffix (a :: ds) t ht
  obtain ⟨tail, htail⟩ := zip_edges a ds (Nat.digits 10 t)
  have hv : a040115 (2 * n ^ 2 + n) = Nat.ofDigits 10 (edgesFrom a ds ++ tail) := by
    unfold a040115
    rw [hd]
    exact congrArg (fun l : List ℕ => Nat.ofDigits 10 l) htail
  refine ⟨n, hn, ⟨2 * n, ?_⟩, ?_⟩
  · have hm : 2 * n * (2 * n + 1) = (2 * n ^ 2 + n) * 2 := by ring
    rw [hm]
    omega
  · rw [hv, Nat.ofDigits_append, edges_length]
    simp [Nat.add_mod]

theorem arbitrary_legal_word_then_one (a : Fin 10) (ds : List (Fin 10)) (K : ℕ) :
    ∃ n : ℕ, K ≤ n ∧ IsTriangular (2 * n ^ 2 + n) ∧
      a040115 (2 * n ^ 2 + n) % 10 ^ (ds.length + 1) =
        Nat.ofDigits 10 (1 :: edgesFrom a ds) % 10 ^ (ds.length + 1) := by
  obtain ⟨b, words, hlen, hedges, hp⟩ := universal_extension 1 (Or.inl rfl) a ds
  simpa only [hlen, hedges] using registered_suffix b words hp K

end W9061561.RegisteredDifferenceSuffix
