import OMAReductions.R_Erdos86_erdos_86_R2

/-!
# Square of an arbitrary odd-face signed cube operator

This finite algebra statement assumes symmetric edge signs of square one
and sign product minus one on every coordinate face. It does not assert
these hypotheses for an arbitrary C4-free graph. Canonical flip involution
and commutation are reused from the proved Erdős 86 reduction interface.
-/

open scoped BigOperators

namespace MathFleet.W33.OddSigning

abbrev Cube (n : ℕ) := Fin n → Bool

abbrev flipCube {n : ℕ} (v : Cube n) (i : Fin n) : Cube n :=
  Function.update v i (!v i)

variable {n : ℕ}

def signedFlip (s : Fin n → Cube n → ℝ) (i : Fin n)
    (f : Cube n → ℝ) (v : Cube n) : ℝ :=
  s i v * f (flipCube v i)

def signedCube (s : Fin n → Cube n → ℝ) (f : Cube n → ℝ) (v : Cube n) : ℝ :=
  ∑ i : Fin n, signedFlip s i f v

lemma signedFlip_sq (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) (i : Fin n) (f : Cube n → ℝ) (v : Cube n) :
    signedFlip s i (signedFlip s i f) v = f v := by
  have hinvol : flipCube (flipCube v i) i = v :=
    OMA.R_Erdos86_erdos_86_R2.flip_invol v i
  change s i v * (s i (flipCube v i) * f (flipCube (flipCube v i) i)) = f v
  rw [hsym i v, hinvol, ← mul_assoc, ← pow_two, hsq i v, one_mul]

lemma signedFlip_pair_coeff (s : Fin n → Cube n → ℝ)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (hface : ∀ (v : Cube n) (i j : Fin n), i ≠ j →
      s i v * s j (flipCube v i) * s i (flipCube v j) * s j v = -1)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    s i v * s j (flipCube v i) = -(s j v * s i (flipCube v j)) := by
  let a : ℝ := s i v * s j (flipCube v i)
  let b : ℝ := s j v * s i (flipCube v j)
  have hb : b * b = 1 := by
    calc
      b * b = (s j v) ^ 2 * (s i (flipCube v j)) ^ 2 := by dsimp [b]; ring
      _ = 1 := by rw [hsq j v, hsq i (flipCube v j)]; norm_num
  have hab : a * b = -1 := by
    calc
      a * b = s i v * s j (flipCube v i) * s i (flipCube v j) * s j v := by
        dsimp [a, b]
        ring
      _ = -1 := hface v i j hij
  change a = -b
  calc
    a = a * (b * b) := by rw [hb]; ring
    _ = (a * b) * b := by ring
    _ = -b := by rw [hab]; ring

lemma signedFlip_anticommute (s : Fin n → Cube n → ℝ)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (hface : ∀ (v : Cube n) (i j : Fin n), i ≠ j →
      s i v * s j (flipCube v i) * s i (flipCube v j) * s j v = -1)
    {i j : Fin n} (hij : i ≠ j) (f : Cube n → ℝ) (v : Cube n) :
    signedFlip s i (signedFlip s j f) v = -(signedFlip s j (signedFlip s i f) v) := by
  have hcomm : flipCube (flipCube v i) j = flipCube (flipCube v j) i :=
    OMA.R_Erdos86_erdos_86_R2.flip_comm v hij
  have hcoeff := signedFlip_pair_coeff s hsq hface v hij
  change s i v * (s j (flipCube v i) * f (flipCube (flipCube v i) j)) =
    -(s j v * (s i (flipCube v j) * f (flipCube (flipCube v j) i)))
  rw [hcomm, ← mul_assoc, ← mul_assoc, hcoeff]
  ring

theorem signedCube_sq_apply (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (hface : ∀ (v : Cube n) (i j : Fin n), i ≠ j →
      s i v * s j (flipCube v i) * s i (flipCube v j) * s j v = -1)
    (f : Cube n → ℝ) (v : Cube n) :
    signedCube s (signedCube s f) v = (n : ℝ) * f v := by
  let A : Fin n → Fin n → ℝ := fun i j => signedFlip s i (signedFlip s j f) v
  have hpairs (i j : Fin n) : A i j + A j i = if i = j then 2 * f v else 0 := by
    by_cases hij : i = j
    · subst j
      dsimp only [A]
      rw [signedFlip_sq s hsym hsq i f v]
      simp <;> ring
    · dsimp only [A]
      rw [signedFlip_anticommute s hsq hface hij f v]
      simp [hij]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, A j i) =
      ∑ i : Fin n, ∑ j : Fin n, A i j := Finset.sum_comm
  have htotal : (∑ i : Fin n, ∑ j : Fin n, (A i j + A j i)) =
      (n : ℝ) * (2 * f v) := by
    simp_rw [hpairs]
    simp
  simp only [Finset.sum_add_distrib] at htotal
  rw [hswap] at htotal
  have hsum : (∑ i : Fin n, ∑ j : Fin n, A i j) = (n : ℝ) * f v := by
    linarith
  calc
    signedCube s (signedCube s f) v = ∑ i : Fin n, ∑ j : Fin n, A i j := by
      simp only [signedCube, signedFlip, Finset.mul_sum, A]
    _ = (n : ℝ) * f v := hsum

theorem signedCube_sq (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (hface : ∀ (v : Cube n) (i j : Fin n), i ≠ j →
      s i v * s j (flipCube v i) * s i (flipCube v j) * s j v = -1)
    (f : Cube n → ℝ) :
    signedCube s (signedCube s f) = fun v => (n : ℝ) * f v := by
  funext v
  exact signedCube_sq_apply s hsym hsq hface f v

end MathFleet.W33.OddSigning

/-!
# Finite Euclidean identities for odd-face cube signings

These lemmas use only a finite real sum pairing. They require the explicit
signing hypotheses from `OddSigning` and make no assertion that those
hypotheses hold for every C4-free cube subgraph.
-/

namespace MathFleet.W33.OddSigning

open scoped BigOperators

variable {n : ℕ}

lemma signedFlip_pairing (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (i : Fin n) (f g : Cube n → ℝ) :
    (∑ v : Cube n, signedFlip s i f v * g v) =
      ∑ v : Cube n, f v * signedFlip s i g v := by
  let h : Cube n → ℝ := fun v => f v * s i v * g (flipCube v i)
  calc
    (∑ v : Cube n, signedFlip s i f v * g v) =
        ∑ v : Cube n, h (flipCube v i) := by
      apply Finset.sum_congr rfl
      intro v _
      have hinvol : flipCube (flipCube v i) i = v :=
        OMA.R_Erdos86_erdos_86_R2.flip_invol v i
      dsimp only [h, signedFlip]
      rw [hsym i v, hinvol]
      ring
    _ = ∑ v : Cube n, h v := OMA.R_Erdos86_erdos_86_R2.sum_flip i h
    _ = ∑ v : Cube n, f v * signedFlip s i g v := by
      apply Finset.sum_congr rfl
      intro v _
      dsimp only [h, signedFlip]
      ring

lemma signedCube_pairing (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (f g : Cube n → ℝ) :
    (∑ v : Cube n, signedCube s f v * g v) =
      ∑ v : Cube n, f v * signedCube s g v := by
  calc
    (∑ v : Cube n, signedCube s f v * g v) =
        ∑ i : Fin n, ∑ v : Cube n, signedFlip s i f v * g v := by
      simp only [signedCube, Finset.sum_mul]
      exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ v : Cube n, f v * signedFlip s i g v := by
      apply Finset.sum_congr rfl
      intro i _
      exact signedFlip_pairing s hsym i f g
    _ = ∑ v : Cube n, f v * signedCube s g v := by
      rw [Finset.sum_comm]
      simp only [signedCube, Finset.mul_sum]

theorem signedCube_sum_sq (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (hface : ∀ (v : Cube n) (i j : Fin n), i ≠ j →
      s i v * s j (flipCube v i) * s i (flipCube v j) * s j v = -1)
    (f : Cube n → ℝ) :
    (∑ v : Cube n, (signedCube s f v) ^ 2) =
      (n : ℝ) * ∑ v : Cube n, (f v) ^ 2 := by
  calc
    (∑ v : Cube n, (signedCube s f v) ^ 2) =
        ∑ v : Cube n, signedCube s f v * signedCube s f v := by
      simp only [pow_two]
    _ = ∑ v : Cube n, f v * signedCube s (signedCube s f) v :=
      signedCube_pairing s hsym f (signedCube s f)
    _ = ∑ v : Cube n, f v * ((n : ℝ) * f v) := by
      simp_rw [signedCube_sq_apply s hsym hsq hface]
    _ = (n : ℝ) * ∑ v : Cube n, (f v) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring

theorem signedCube_pairing_sq_le (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (hface : ∀ (v : Cube n) (i j : Fin n), i ≠ j →
      s i v * s j (flipCube v i) * s i (flipCube v j) * s j v = -1)
    (f g : Cube n → ℝ) :
    (∑ v : Cube n, f v * signedCube s g v) ^ 2 ≤
      (n : ℝ) * (∑ v : Cube n, (f v) ^ 2) * ∑ v : Cube n, (g v) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (signedCube s g)
  rw [signedCube_sum_sq s hsym hsq hface g] at h
  simpa only [mul_assoc, mul_left_comm] using h

theorem total_signed_sum_sq_le (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (hface : ∀ (v : Cube n) (i j : Fin n), i ≠ j →
      s i v * s j (flipCube v i) * s i (flipCube v j) * s j v = -1) :
    (∑ v : Cube n, ∑ i : Fin n, s i v) ^ 2 ≤
      (n : ℝ) * (Fintype.card (Cube n) : ℝ) * (Fintype.card (Cube n) : ℝ) := by
  have h := signedCube_pairing_sq_le s hsym hsq hface (fun _ => 1) (fun _ => 1)
  simpa only [signedCube, signedFlip, mul_one, one_mul, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

end MathFleet.W33.OddSigning

/-!
# Edge-count consequence for a graph whose sign product is odd on every face

The additional odd-face hypothesis is explicit. C4-freeness alone does not
imply it. This is a quantitative bound for that restricted class and is not
the unrestricted Erdős 86 theorem.
-/

namespace MathFleet.W33.OddSigning

open scoped BigOperators Classical

variable {n : ℕ}

noncomputable def edgeSign (H : SimpleGraph (Cube n)) (i : Fin n) (v : Cube n) : ℝ :=
  if H.Adj v (flipCube v i) then 1 else -1

lemma edgeSign_symm (H : SimpleGraph (Cube n)) (i : Fin n) (v : Cube n) :
    edgeSign H i (flipCube v i) = edgeSign H i v := by
  have hinvol : flipCube (flipCube v i) i = v :=
    OMA.R_Erdos86_erdos_86_R2.flip_invol v i
  have hadj : H.Adj (flipCube v i) v ↔ H.Adj v (flipCube v i) := H.adj_comm _ _
  simp only [edgeSign, hinvol, hadj]

lemma edgeSign_sq (H : SimpleGraph (Cube n)) (i : Fin n) (v : Cube n) :
    (edgeSign H i v) ^ 2 = 1 := by
  unfold edgeSign
  split_ifs <;> norm_num

lemma sum_edgeSign (H : SimpleGraph (Cube n)) (hH : H ≤ SimpleGraph.hypercube n) :
    (∑ v : Cube n, ∑ i : Fin n, edgeSign H i v) =
      4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (Fintype.card (Cube n) : ℝ) := by
  have hadj : (∑ v : Cube n, ∑ i : Fin n,
      if H.Adj v (flipCube v i) then (1 : ℝ) else 0) = 2 * (H.edgeSet.ncard : ℝ) := by
    rw [Finset.sum_comm]
    exact_mod_cast OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree H hH
  have hpoint (v : Cube n) (i : Fin n) : edgeSign H i v =
      2 * (if H.Adj v (flipCube v i) then (1 : ℝ) else 0) - 1 := by
    unfold edgeSign
    split_ifs <;> norm_num
  calc
    (∑ v : Cube n, ∑ i : Fin n, edgeSign H i v) =
        ∑ v : Cube n, (2 * (∑ i : Fin n,
          if H.Adj v (flipCube v i) then (1 : ℝ) else 0) - (n : ℝ)) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [hpoint, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ = 2 * (∑ v : Cube n, ∑ i : Fin n,
          if H.Adj v (flipCube v i) then (1 : ℝ) else 0) -
        (Fintype.card (Cube n) : ℝ) * (n : ℝ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (Fintype.card (Cube n) : ℝ) := by
      rw [hadj]
      ring

theorem edge_count_deviation_sq_le (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n)
    (hface : ∀ (v : Cube n) (i j : Fin n), i ≠ j →
      edgeSign H i v * edgeSign H j (flipCube v i) *
        edgeSign H i (flipCube v j) * edgeSign H j v = -1) :
    (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (Fintype.card (Cube n) : ℝ)) ^ 2 ≤
      (n : ℝ) * (Fintype.card (Cube n) : ℝ) * (Fintype.card (Cube n) : ℝ) := by
  have h := total_signed_sum_sq_le (edgeSign H) (edgeSign_symm H) (edgeSign_sq H) hface
  rwa [sum_edgeSign H hH] at h

theorem edge_count_le_odd_face (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n)
    (hface : ∀ (v : Cube n) (i j : Fin n), i ≠ j →
      edgeSign H i v * edgeSign H j (flipCube v i) *
        edgeSign H i (flipCube v j) * edgeSign H j v = -1) :
    (H.edgeSet.ncard : ℝ) ≤
      ((n : ℝ) + Real.sqrt (n : ℝ)) * (2 : ℝ) ^ n / 4 := by
  let N : ℝ := Fintype.card (Cube n)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hdev : (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N) ^ 2 ≤ (n : ℝ) * N * N :=
    edge_count_deviation_sq_le H hH hface
  have habs : |4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N| ≤ Real.sqrt (n : ℝ) * N := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hN)).mp
    calc
      |4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N| ^ 2 =
          (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N) ^ 2 := sq_abs _
      _ ≤ (n : ℝ) * N * N := hdev
      _ = (Real.sqrt (n : ℝ) * N) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn]
        ring
  have hle := (le_abs_self (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N)).trans habs
  have hcard : Fintype.card (Cube n) = 2 ^ n := by
    simp [Cube, Fintype.card_pi, Fintype.card_bool]
  have hNval : N = (2 : ℝ) ^ n := by
    dsimp only [N]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  rw [hNval] at hle
  linarith

end MathFleet.W33.OddSigning

/-!
# Quantitative control by the number of even signed faces

An even face means that the product of its four edge signs equals one.
Coordinate pairs are ordered in `evenPairCount` and unordered in
`evenFaceCount`; the exact factor of two is proved below. The estimates
retain an explicit bound on these counts and do not deduce one from
C4-freeness.
-/

namespace MathFleet.W33.EvenFaceBound

open MathFleet.W33.OddSigning
open scoped BigOperators Classical

variable {n : ℕ}

abbrev opposite (v : Cube n) (i j : Fin n) : Cube n :=
  flipCube (flipCube v i) j

def faceProduct (s : Fin n → Cube n → ℝ) (v : Cube n) (i j : Fin n) : ℝ :=
  s i v * s j (flipCube v i) * s i (flipCube v j) * s j v

def evenPair (s : Fin n → Cube n → ℝ) (v : Cube n) (i j : Fin n) : Prop :=
  i ≠ j ∧ faceProduct s v i j = 1

noncomputable def evenPairCount (s : Fin n → Cube n → ℝ) (v : Cube n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if evenPair s v i j then 1 else 0

noncomputable def evenFaceCount (s : Fin n → Cube n → ℝ) (v : Cube n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ faceProduct s v i j = 1 then 1 else 0

lemma faceProduct_comm (s : Fin n → Cube n → ℝ) (v : Cube n) (i j : Fin n) :
    faceProduct s v i j = faceProduct s v j i := by
  unfold faceProduct
  ring

lemma faceProduct_flip_left (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    faceProduct s (flipCube v i) i j = faceProduct s v i j := by
  have hinvol : flipCube (flipCube v i) i = v :=
    OMA.R_Erdos86_erdos_86_R2.flip_invol v i
  have hcomm : flipCube (flipCube v i) j = flipCube (flipCube v j) i :=
    OMA.R_Erdos86_erdos_86_R2.flip_comm v hij
  unfold faceProduct
  rw [hsym i v, hinvol, hcomm, hsym i (flipCube v j)]
  ring

lemma faceProduct_flip_right (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    faceProduct s (flipCube v j) i j = faceProduct s v i j := by
  calc
    faceProduct s (flipCube v j) i j = faceProduct s (flipCube v j) j i :=
      faceProduct_comm s _ i j
    _ = faceProduct s v j i := faceProduct_flip_left s hsym v hij.symm
    _ = faceProduct s v i j := faceProduct_comm s v j i

lemma evenPair_opposite (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (v : Cube n) (i j : Fin n) :
    evenPair s (opposite v i j) i j ↔ evenPair s v i j := by
  by_cases hij : i = j
  · simp [evenPair, hij]
  · unfold evenPair
    change (i ≠ j ∧ faceProduct s (flipCube (flipCube v i) j) i j = 1) ↔ _
    rw [faceProduct_flip_right s hsym (flipCube v i) hij,
      faceProduct_flip_left s hsym v hij]

lemma sum_opposite (i j : Fin n) (h : Cube n → ℝ) :
    (∑ v : Cube n, h (opposite v i j)) = ∑ v : Cube n, h v := by
  calc
    (∑ v : Cube n, h (opposite v i j)) =
        ∑ v : Cube n, h (flipCube v j) :=
      OMA.R_Erdos86_erdos_86_R2.sum_flip i (fun v => h (flipCube v j))
    _ = ∑ v : Cube n, h v := OMA.R_Erdos86_erdos_86_R2.sum_flip j h

lemma sum_evenPair_opposite (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (i j : Fin n) (f : Cube n → ℝ) :
    (∑ v : Cube n, if evenPair s v i j then (f (opposite v i j)) ^ 2 else 0) =
      ∑ v : Cube n, if evenPair s v i j then (f v) ^ 2 else 0 := by
  let h : Cube n → ℝ := fun v => if evenPair s v i j then (f v) ^ 2 else 0
  calc
    (∑ v : Cube n, if evenPair s v i j then (f (opposite v i j)) ^ 2 else 0) =
        ∑ v : Cube n, h (opposite v i j) := by
      apply Finset.sum_congr rfl
      intro v _
      simp only [h, evenPair_opposite s hsym]
    _ = ∑ v : Cube n, h v := sum_opposite i j h
    _ = ∑ v : Cube n, if evenPair s v i j then (f v) ^ 2 else 0 := rfl

lemma evenPairCount_eq_twice (s : Fin n → Cube n → ℝ) (v : Cube n) :
    evenPairCount s v = 2 * evenFaceCount s v := by
  have hpoint (i j : Fin n) :
      (if evenPair s v i j then (1 : ℕ) else 0) =
        (if i < j ∧ faceProduct s v i j = 1 then 1 else 0) +
        (if j < i ∧ faceProduct s v i j = 1 then 1 else 0) := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · simp [evenPair, ne_of_lt hlt, hlt, not_lt_of_ge (le_of_lt hlt)]
    · subst j
      simp [evenPair]
    · simp [evenPair, (ne_of_lt hgt).symm, hgt, not_lt_of_ge (le_of_lt hgt)]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n,
        if j < i ∧ faceProduct s v i j = 1 then (1 : ℕ) else 0) =
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ faceProduct s v i j = 1 then (1 : ℕ) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [faceProduct_comm s v j i]
  unfold evenPairCount evenFaceCount
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [hswap]
  omega

lemma sign_pair_quadratic (a b x y : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (a + b) * x * y ≤ if a * b = 1 then x ^ 2 + y ^ 2 else 0 := by
  rcases sq_eq_one_iff.mp ha with ha | ha <;>
    rcases sq_eq_one_iff.mp hb with hb | hb <;>
    rw [ha, hb] <;> norm_num <;>
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

lemma signedFlip_pair_bound (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (f : Cube n → ℝ) (v : Cube n) (i j : Fin n) :
    f v * (signedFlip s i (signedFlip s j f) v + signedFlip s j (signedFlip s i f) v) ≤
      (if i = j then 2 * (f v) ^ 2 else 0) +
      (if evenPair s v i j then (f v) ^ 2 + (f (opposite v i j)) ^ 2 else 0) := by
  by_cases hij : i = j
  · subst j
    simp [evenPair, signedFlip_sq s hsym hsq] <;> nlinarith
  · let a : ℝ := s i v * s j (flipCube v i)
    let b : ℝ := s j v * s i (flipCube v j)
    have ha : a ^ 2 = 1 := by
      dsimp only [a]
      rw [mul_pow, hsq i v, hsq j (flipCube v i)]
      norm_num
    have hb : b ^ 2 = 1 := by
      dsimp only [b]
      rw [mul_pow, hsq j v, hsq i (flipCube v j)]
      norm_num
    have hcomm : flipCube (flipCube v i) j = flipCube (flipCube v j) i :=
      OMA.R_Erdos86_erdos_86_R2.flip_comm v hij
    have hexpand :
        f v * (signedFlip s i (signedFlip s j f) v + signedFlip s j (signedFlip s i f) v) =
          (a + b) * f v * f (opposite v i j) := by
      dsimp only [signedFlip, a, b, opposite]
      rw [← hcomm]
      ring
    have hprod : faceProduct s v i j = a * b := by
      dsimp only [faceProduct, a, b]
      ring
    rw [hexpand]
    simpa [evenPair, hij, hprod] using
      sign_pair_quadratic a b (f v) (f (opposite v i j)) ha hb

lemma sum_evenPair_sq (s : Fin n → Cube n → ℝ) (v : Cube n) (f : Cube n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if evenPair s v i j then (f v) ^ 2 else 0) =
      (evenPairCount s v : ℝ) * (f v) ^ 2 := by
  simp only [evenPairCount, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : evenPair s v i j <;> simp [h]

theorem signedCube_sum_sq_le_evenPairWeighted (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) (f : Cube n → ℝ) :
    (∑ v : Cube n, (signedCube s f v) ^ 2) ≤
      ∑ v : Cube n, ((n : ℝ) + (evenPairCount s v : ℝ)) * (f v) ^ 2 := by
  let T : Cube n → Fin n → Fin n → ℝ :=
    fun v i j => f v * signedFlip s i (signedFlip s j f) v
  let C : ℝ := ∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
    if evenPair s v i j then (f v) ^ 2 else 0
  have hQ : (∑ v : Cube n, (signedCube s f v) ^ 2) =
      ∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n, T v i j := by
    calc
      (∑ v : Cube n, (signedCube s f v) ^ 2) =
          ∑ v : Cube n, signedCube s f v * signedCube s f v := by
        simp only [pow_two]
      _ = ∑ v : Cube n, f v * signedCube s (signedCube s f) v :=
        signedCube_pairing s hsym f (signedCube s f)
      _ = ∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n, T v i j := by
        simp only [T, signedCube, signedFlip, Finset.mul_sum]
  have hswap : (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n, T v j i) =
      ∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n, T v i j := by
    apply Finset.sum_congr rfl
    intro v _
    exact Finset.sum_comm
  have hpaired :
      (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
        f v * (signedFlip s i (signedFlip s j f) v + signedFlip s j (signedFlip s i f) v)) =
        2 * ∑ v : Cube n, (signedCube s f v) ^ 2 := by
    calc
      _ = (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n, T v i j) +
          (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n, T v j i) := by
        simp only [T, mul_add, Finset.sum_add_distrib]
      _ = 2 * ∑ v : Cube n, (signedCube s f v) ^ 2 := by
        rw [hswap, ← hQ]
        ring
  have hdiag :
      (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
        if i = j then 2 * (f v) ^ 2 else 0) =
        2 * (n : ℝ) * ∑ v : Cube n, (f v) ^ 2 := by
    calc
      _ = ∑ v : Cube n, (n : ℝ) * (2 * (f v) ^ 2) := by simp
      _ = 2 * (n : ℝ) * ∑ v : Cube n, (f v) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
  have horder (g : Cube n → Fin n → Fin n → ℝ) :
      (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n, g v i j) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ v : Cube n, g v i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have htail :
      (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
        if evenPair s v i j then (f (opposite v i j)) ^ 2 else 0) = C := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ v : Cube n,
          if evenPair s v i j then (f (opposite v i j)) ^ 2 else 0 := horder _
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ v : Cube n,
          if evenPair s v i j then (f v) ^ 2 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact sum_evenPair_opposite s hsym i j f
      _ = C := (horder (fun v i j => if evenPair s v i j then (f v) ^ 2 else 0)).symm
  have hpoint (v : Cube n) (i j : Fin n) :
      (if evenPair s v i j then (f v) ^ 2 + (f (opposite v i j)) ^ 2 else 0) =
        (if evenPair s v i j then (f v) ^ 2 else 0) +
        (if evenPair s v i j then (f (opposite v i j)) ^ 2 else 0) := by
    by_cases h : evenPair s v i j <;> simp [h]
  have hdefect :
      (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
        if evenPair s v i j then (f v) ^ 2 + (f (opposite v i j)) ^ 2 else 0) = 2 * C := by
    calc
      _ = C + (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
          if evenPair s v i j then (f (opposite v i j)) ^ 2 else 0) := by
        simp only [hpoint, Finset.sum_add_distrib, C]
      _ = 2 * C := by rw [htail]; ring
  have htotal :
      (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
        f v * (signedFlip s i (signedFlip s j f) v + signedFlip s j (signedFlip s i f) v)) ≤
        (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
          if i = j then 2 * (f v) ^ 2 else 0) +
        (∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
          if evenPair s v i j then (f v) ^ 2 + (f (opposite v i j)) ^ 2 else 0) := by
    calc
      _ ≤ ∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
          ((if i = j then 2 * (f v) ^ 2 else 0) +
           (if evenPair s v i j then (f v) ^ 2 + (f (opposite v i j)) ^ 2 else 0)) :=
        Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => signedFlip_pair_bound s hsym hsq f v i j
      _ = _ := by simp only [Finset.sum_add_distrib]
  rw [hpaired, hdiag, hdefect] at htotal
  have hcount : C = ∑ v : Cube n, (evenPairCount s v : ℝ) * (f v) ^ 2 := by
    apply Finset.sum_congr rfl
    intro v _
    exact sum_evenPair_sq s v f
  calc
    (∑ v : Cube n, (signedCube s f v) ^ 2) ≤
        (n : ℝ) * (∑ v : Cube n, (f v) ^ 2) + C := by nlinarith only [htotal]
    _ = ∑ v : Cube n, ((n : ℝ) + (evenPairCount s v : ℝ)) * (f v) ^ 2 := by
      rw [Finset.mul_sum, hcount, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      ring

theorem signedCube_sum_sq_le_evenFaces (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) (E : ℕ)
    (hE : ∀ v : Cube n, evenFaceCount s v ≤ E) (f : Cube n → ℝ) :
    (∑ v : Cube n, (signedCube s f v) ^ 2) ≤
      ((n : ℝ) + 2 * (E : ℝ)) * ∑ v : Cube n, (f v) ^ 2 := by
  calc
    _ ≤ ∑ v : Cube n, ((n : ℝ) + (evenPairCount s v : ℝ)) * (f v) ^ 2 :=
      signedCube_sum_sq_le_evenPairWeighted s hsym hsq f
    _ ≤ ∑ v : Cube n, ((n : ℝ) + 2 * (E : ℝ)) * (f v) ^ 2 := by
      apply Finset.sum_le_sum
      intro v _
      have hpair : evenPairCount s v ≤ 2 * E := by
        rw [evenPairCount_eq_twice]
        exact Nat.mul_le_mul_left 2 (hE v)
      have hpairR : (evenPairCount s v : ℝ) ≤ 2 * (E : ℝ) := by exact_mod_cast hpair
      exact mul_le_mul_of_nonneg_right (add_le_add_right hpairR _) (sq_nonneg _)
    _ = ((n : ℝ) + 2 * (E : ℝ)) * ∑ v : Cube n, (f v) ^ 2 := by
      rw [Finset.mul_sum]

theorem signedCube_pairing_sq_le_evenFaces (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) (E : ℕ)
    (hE : ∀ v : Cube n, evenFaceCount s v ≤ E) (f g : Cube n → ℝ) :
    (∑ v : Cube n, f v * signedCube s g v) ^ 2 ≤
      ((n : ℝ) + 2 * (E : ℝ)) *
        (∑ v : Cube n, (f v) ^ 2) * ∑ v : Cube n, (g v) ^ 2 := by
  calc
    _ ≤ (∑ v : Cube n, (f v) ^ 2) * ∑ v : Cube n, (signedCube s g v) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (signedCube s g)
    _ ≤ (∑ v : Cube n, (f v) ^ 2) *
        (((n : ℝ) + 2 * (E : ℝ)) * ∑ v : Cube n, (g v) ^ 2) :=
      mul_le_mul_of_nonneg_left (signedCube_sum_sq_le_evenFaces s hsym hsq E hE g)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ = ((n : ℝ) + 2 * (E : ℝ)) *
        (∑ v : Cube n, (f v) ^ 2) * ∑ v : Cube n, (g v) ^ 2 := by ring

theorem total_signed_sum_sq_le_evenFaces (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) (E : ℕ)
    (hE : ∀ v : Cube n, evenFaceCount s v ≤ E) :
    (∑ v : Cube n, ∑ i : Fin n, s i v) ^ 2 ≤
      ((n : ℝ) + 2 * (E : ℝ)) *
        (Fintype.card (Cube n) : ℝ) * (Fintype.card (Cube n) : ℝ) := by
  have h := signedCube_pairing_sq_le_evenFaces s hsym hsq E hE (fun _ => 1) (fun _ => 1)
  simpa only [signedCube, signedFlip, mul_one, one_mul, one_pow,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

theorem edge_count_deviation_sq_le_evenFaces (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (E : ℕ)
    (hE : ∀ v : Cube n, evenFaceCount (edgeSign H) v ≤ E) :
    (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (Fintype.card (Cube n) : ℝ)) ^ 2 ≤
      ((n : ℝ) + 2 * (E : ℝ)) *
        (Fintype.card (Cube n) : ℝ) * (Fintype.card (Cube n) : ℝ) := by
  have h := total_signed_sum_sq_le_evenFaces (edgeSign H) (edgeSign_symm H)
    (edgeSign_sq H) E hE
  rwa [sum_edgeSign H hH] at h

theorem edge_count_le_evenFaces (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (E : ℕ)
    (hE : ∀ v : Cube n, evenFaceCount (edgeSign H) v ≤ E) :
    (H.edgeSet.ncard : ℝ) ≤
      ((n : ℝ) + Real.sqrt ((n : ℝ) + 2 * (E : ℝ))) * (2 : ℝ) ^ n / 4 := by
  let N : ℝ := Fintype.card (Cube n)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hL : 0 ≤ (n : ℝ) + 2 * (E : ℝ) := by positivity
  have hdev : (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N) ^ 2 ≤
      ((n : ℝ) + 2 * (E : ℝ)) * N * N := edge_count_deviation_sq_le_evenFaces H hH E hE
  have habs : |4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N| ≤
      Real.sqrt ((n : ℝ) + 2 * (E : ℝ)) * N := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hN)).mp
    calc
      |4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N| ^ 2 =
          (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N) ^ 2 := sq_abs _
      _ ≤ ((n : ℝ) + 2 * (E : ℝ)) * N * N := hdev
      _ = (Real.sqrt ((n : ℝ) + 2 * (E : ℝ)) * N) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hL]
        ring
  have hle := (le_abs_self (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N)).trans habs
  have hcard : Fintype.card (Cube n) = 2 ^ n := by
    simp [Cube, Fintype.card_pi, Fintype.card_bool]
  have hNval : N = (2 : ℝ) ^ n := by
    dsimp only [N]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  rw [hNval] at hle
  linarith

end MathFleet.W33.EvenFaceBound

/-!
# A density bound using the average number of even faces

The constant-vector consequence of the weighted estimate depends on the
sum of even-face counts rather than their maximum. This does not replace
the uniform hypothesis in the operator bound for arbitrary vectors.
-/

namespace MathFleet.W33.EvenFaceBound

open MathFleet.W33.OddSigning
open scoped BigOperators Classical

variable {n : ℕ}

theorem sum_signed_row_sq_le (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) :
    (∑ v : Cube n, (∑ i : Fin n, s i v) ^ 2) ≤
      (n : ℝ) * (Fintype.card (Cube n) : ℝ) +
        2 * ∑ v : Cube n, (evenFaceCount s v : ℝ) := by
  calc
    _ ≤ ∑ v : Cube n, ((n : ℝ) + (evenPairCount s v : ℝ)) := by
      simpa only [signedCube, signedFlip, mul_one, one_pow] using
        signedCube_sum_sq_le_evenPairWeighted s hsym hsq (fun _ => 1)
    _ = (n : ℝ) * (Fintype.card (Cube n) : ℝ) +
        2 * ∑ v : Cube n, (evenFaceCount s v : ℝ) := by
      simp only [evenPairCount_eq_twice, Nat.cast_mul, Nat.cast_ofNat,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring

theorem total_signed_sum_sq_le_average_evenFaces (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) :
    (∑ v : Cube n, ∑ i : Fin n, s i v) ^ 2 ≤
      (Fintype.card (Cube n) : ℝ) *
        ((n : ℝ) * (Fintype.card (Cube n) : ℝ) +
          2 * ∑ v : Cube n, (evenFaceCount s v : ℝ)) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Cube n => (1 : ℝ)) (fun v => ∑ i : Fin n, s i v)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hcs
  calc
    _ ≤ (Fintype.card (Cube n) : ℝ) *
        ∑ v : Cube n, (∑ i : Fin n, s i v) ^ 2 := hcs
    _ ≤ (Fintype.card (Cube n) : ℝ) *
        ((n : ℝ) * (Fintype.card (Cube n) : ℝ) +
          2 * ∑ v : Cube n, (evenFaceCount s v : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_signed_row_sq_le s hsym hsq) (Nat.cast_nonneg _)

theorem edge_count_deviation_sq_le_average_evenFaces (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) :
    (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (Fintype.card (Cube n) : ℝ)) ^ 2 ≤
      (Fintype.card (Cube n) : ℝ) *
        ((n : ℝ) * (Fintype.card (Cube n) : ℝ) +
          2 * ∑ v : Cube n, (evenFaceCount (edgeSign H) v : ℝ)) := by
  have h := total_signed_sum_sq_le_average_evenFaces (edgeSign H)
    (edgeSign_symm H) (edgeSign_sq H)
  rwa [sum_edgeSign H hH] at h

theorem edge_count_deviation_sq_le_average_budget (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (E : ℝ)
    (hE : (∑ v : Cube n, (evenFaceCount (edgeSign H) v : ℝ)) ≤
      E * (Fintype.card (Cube n) : ℝ)) :
    (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (Fintype.card (Cube n) : ℝ)) ^ 2 ≤
      ((n : ℝ) + 2 * E) *
        (Fintype.card (Cube n) : ℝ) * (Fintype.card (Cube n) : ℝ) := by
  calc
    _ ≤ (Fintype.card (Cube n) : ℝ) *
        ((n : ℝ) * (Fintype.card (Cube n) : ℝ) +
          2 * ∑ v : Cube n, (evenFaceCount (edgeSign H) v : ℝ)) :=
      edge_count_deviation_sq_le_average_evenFaces H hH
    _ ≤ (Fintype.card (Cube n) : ℝ) *
        ((n : ℝ) * (Fintype.card (Cube n) : ℝ) +
          2 * (E * (Fintype.card (Cube n) : ℝ))) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hE (by norm_num)) _)
        (Nat.cast_nonneg _)
    _ = ((n : ℝ) + 2 * E) *
        (Fintype.card (Cube n) : ℝ) * (Fintype.card (Cube n) : ℝ) := by ring

theorem edge_count_le_average_evenFaces (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (E : ℝ)
    (hE : (∑ v : Cube n, (evenFaceCount (edgeSign H) v : ℝ)) ≤
      E * (Fintype.card (Cube n) : ℝ)) :
    (H.edgeSet.ncard : ℝ) ≤
      ((n : ℝ) + Real.sqrt ((n : ℝ) + 2 * E)) * (2 : ℝ) ^ n / 4 := by
  let N : ℝ := Fintype.card (Cube n)
  have hNpos : 0 < N := by
    have hnat : 0 < Fintype.card (Cube n) := Fintype.card_pos
    dsimp only [N]
    exact_mod_cast hnat
  have hsum_nonneg : 0 ≤ ∑ v : Cube n, (evenFaceCount (edgeSign H) v : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hprod : 0 ≤ E * N := hsum_nonneg.trans hE
  have hEnonneg : 0 ≤ E := by
    by_contra h
    have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge h) hNpos
    linarith
  have hL : 0 ≤ (n : ℝ) + 2 * E := by positivity
  have hdev : (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N) ^ 2 ≤
      ((n : ℝ) + 2 * E) * N * N := edge_count_deviation_sq_le_average_budget H hH E hE
  have habs : |4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N| ≤
      Real.sqrt ((n : ℝ) + 2 * E) * N := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hNpos.le)).mp
    calc
      |4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N| ^ 2 =
          (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N) ^ 2 := sq_abs _
      _ ≤ ((n : ℝ) + 2 * E) * N * N := hdev
      _ = (Real.sqrt ((n : ℝ) + 2 * E) * N) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hL]
        ring
  have hle := (le_abs_self (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N)).trans habs
  have hcard : Fintype.card (Cube n) = 2 ^ n := by
    simp [Cube, Fintype.card_pi, Fintype.card_bool]
  have hNval : N = (2 : ℝ) ^ n := by
    dsimp only [N]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  rw [hNval] at hle
  linarith

end MathFleet.W33.EvenFaceBound

/-!
# Conditional asymptotic density from average even-face control

The little-o hypothesis is an explicit assumption on the graph family.
Nothing here proves it for arbitrary C4-free cube graphs. In particular,
the alternating-layer examples show that it is a sufficient condition,
not a necessary condition for asymptotic density one half.
-/

namespace MathFleet.W33.AsymptoticDensity

open MathFleet.W33.OddSigning MathFleet.W33.EvenFaceBound
open Filter Asymptotics
open scoped BigOperators Classical Topology

variable {n : ℕ}

noncomputable def cubeDensity (H : SimpleGraph (Cube n)) : ℝ :=
  2 * (H.edgeSet.ncard : ℝ) / ((n : ℝ) * (Fintype.card (Cube n) : ℝ))

noncomputable def averageEvenFaces (H : SimpleGraph (Cube n)) : ℝ :=
  (∑ v : Cube n, (evenFaceCount (edgeSign H) v : ℝ)) / (Fintype.card (Cube n) : ℝ)

theorem cubeDensity_sub_half_sq_le (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (hn : 0 < n) :
    (cubeDensity H - (1 / 2 : ℝ)) ^ 2 ≤
      (1 / 4 : ℝ) / (n : ℝ) + (1 / 2 : ℝ) * (averageEvenFaces H / (n : ℝ) ^ 2) := by
  let N : ℝ := Fintype.card (Cube n)
  let S : ℝ := ∑ v : Cube n, (evenFaceCount (edgeSign H) v : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hN : 0 < N := by
    have hnat : 0 < Fintype.card (Cube n) := Fintype.card_pos
    dsimp only [N]
    exact_mod_cast hnat
  have hden : 0 < 4 * (n : ℝ) ^ 2 * N ^ 2 := by positivity
  have hdev := edge_count_deviation_sq_le_average_evenFaces H hH
  change (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N) ^ 2 ≤
    N * ((n : ℝ) * N + 2 * S) at hdev
  change (2 * (H.edgeSet.ncard : ℝ) / ((n : ℝ) * N) - (1 / 2 : ℝ)) ^ 2 ≤
    (1 / 4 : ℝ) / (n : ℝ) + (1 / 2 : ℝ) * ((S / N) / (n : ℝ) ^ 2)
  calc
    _ = (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * N) ^ 2 /
        (4 * (n : ℝ) ^ 2 * N ^ 2) := by
      field_simp [hnR.ne', hN.ne'] <;> ring
    _ ≤ (N * ((n : ℝ) * N + 2 * S)) / (4 * (n : ℝ) ^ 2 * N ^ 2) :=
      div_le_div_of_nonneg_right hdev hden.le
    _ = (1 / 4 : ℝ) / (n : ℝ) + (1 / 2 : ℝ) * ((S / N) / (n : ℝ) ^ 2) := by
      field_simp [hnR.ne', hN.ne'] <;> ring

theorem cubeDensity_tendsto_half_of_average_evenFaces_isLittleO
    (H : (n : ℕ) → SimpleGraph (Cube n))
    (hH : ∀ n, H n ≤ SimpleGraph.hypercube n)
    (hsmall : (fun n : ℕ => averageEvenFaces (H n)) =o[atTop] (fun n => (n : ℝ) ^ 2)) :
    Tendsto (fun n => cubeDensity (H n)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hratio : Tendsto (fun n : ℕ => averageEvenFaces (H n) / (n : ℝ) ^ 2)
      atTop (𝓝 (0 : ℝ)) := hsmall.tendsto_div_nhds_zero
  have hfirst : Tendsto (fun n : ℕ => (1 / 4 : ℝ) / (n : ℝ)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_div_atTop_nhds_zero_nat (1 / 4 : ℝ)
  have hsecond : Tendsto
      (fun n : ℕ => (1 / 2 : ℝ) * (averageEvenFaces (H n) / (n : ℝ) ^ 2))
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using hratio.const_mul (1 / 2 : ℝ)
  have hupper : Tendsto
      (fun n : ℕ => (1 / 4 : ℝ) / (n : ℝ) +
        (1 / 2 : ℝ) * (averageEvenFaces (H n) / (n : ℝ) ^ 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_add] using hfirst.add hsecond
  have hbound : ∀ᶠ n : ℕ in atTop,
      (cubeDensity (H n) - (1 / 2 : ℝ)) ^ 2 ≤
        (1 / 4 : ℝ) / (n : ℝ) +
          (1 / 2 : ℝ) * (averageEvenFaces (H n) / (n : ℝ) ^ 2) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact cubeDensity_sub_half_sq_le (H n) (hH n) (by omega)
  have hsq : Tendsto (fun n : ℕ => (cubeDensity (H n) - (1 / 2 : ℝ)) ^ 2)
      atTop (𝓝 (0 : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => sq_nonneg _) hbound
  have hdiff : Tendsto (fun n : ℕ => cubeDensity (H n) - (1 / 2 : ℝ))
      atTop (𝓝 (0 : ℝ)) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsq.sqrt
  simpa only [sub_add_cancel, zero_add] using
    hdiff.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))

theorem eventually_edge_count_lt_half_add_of_average_evenFaces_isLittleO
    (H : (n : ℕ) → SimpleGraph (Cube n))
    (hH : ∀ n, H n ≤ SimpleGraph.hypercube n)
    (hsmall : (fun n : ℕ => averageEvenFaces (H n)) =o[atTop] (fun n => (n : ℝ) ^ 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((H n).edgeSet.ncard : ℝ) < (1 / 2 + ε) * (n : ℝ) * (2 : ℝ) ^ (n - 1 : ℕ) := by
  have hd := cubeDensity_tendsto_half_of_average_evenFaces_isLittleO H hH hsmall
  have hlt : ∀ᶠ n : ℕ in atTop, cubeDensity (H n) < (1 / 2 + ε : ℝ) :=
    hd.eventually (Iio_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 / 2 + ε))
  filter_upwards [hlt, eventually_ge_atTop 1] with n hρ hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN : 0 < (Fintype.card (Cube n) : ℝ) := by
    have hnat : 0 < Fintype.card (Cube n) := Fintype.card_pos
    exact_mod_cast hnat
  have hden : 0 < (n : ℝ) * (Fintype.card (Cube n) : ℝ) := mul_pos hnR hN
  change 2 * ((H n).edgeSet.ncard : ℝ) /
      ((n : ℝ) * (Fintype.card (Cube n) : ℝ)) < (1 / 2 + ε : ℝ) at hρ
  have hedge := (div_lt_iff₀ hden).mp hρ
  have hcardNat : Fintype.card (Cube n) = 2 ^ n := by
    simp [Cube, Fintype.card_pi, Fintype.card_bool]
  have hcard : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ n := by
    rw [hcardNat, Nat.cast_pow, Nat.cast_ofNat]
  have hsplit : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1 : ℕ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  rw [hcard, hsplit] at hedge
  nlinarith only [hedge]

end MathFleet.W33.AsymptoticDensity
#print "FLEET_AUDIT_40ffba584349192221005b0a64d0fdef"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_invol
#print "FLEET_AUDIT_74ed13dfc7cd4a65ac9526fceb1819cb"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_comm
#print "FLEET_AUDIT_e95d15832ca7d4745d676c9192df74cf"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.sum_flip
#print "FLEET_AUDIT_854f9596a3f1668652c2d9279fdabc69"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree
#print "FLEET_AUDIT_135422e01d71d9bcadad11c7bcd872bf"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_sq
#print "FLEET_AUDIT_4695b182f2f3ac8e565ec17c9d2bc387"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_pair_coeff
#print "FLEET_AUDIT_0031411370013623e7b9998f834d4020"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_anticommute
#print "FLEET_AUDIT_a4a99a36b2770ab91ce5294f42685f80"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sq_apply
#print "FLEET_AUDIT_c2e756780ff95255b175263ac6e63cf2"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sq
#print "FLEET_AUDIT_d32380a974d80e558a96433be406eb0a"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_pairing
#print "FLEET_AUDIT_4b69a1b71aa5ecac709927606994bc71"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_pairing
#print "FLEET_AUDIT_3c20ec1caa5eaea744b9d2689141096a"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sum_sq
#print "FLEET_AUDIT_530b66833f6ab4436fea622ce6fb71de"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_pairing_sq_le
#print "FLEET_AUDIT_e8b8ed55e438121d9286810d60678272"
#print axioms _root_.MathFleet.W33.OddSigning.total_signed_sum_sq_le
#print "FLEET_AUDIT_5997b21b21955a8fb17d16c905f47efa"
#print axioms _root_.MathFleet.W33.OddSigning.edgeSign_symm
#print "FLEET_AUDIT_6865b6d13b6a2b71d61e169543d71123"
#print axioms _root_.MathFleet.W33.OddSigning.edgeSign_sq
#print "FLEET_AUDIT_8a489b071581435f3773ba2d8e76347d"
#print axioms _root_.MathFleet.W33.OddSigning.sum_edgeSign
#print "FLEET_AUDIT_f80b2d8856294c069bf2a28adaed574a"
#print axioms _root_.MathFleet.W33.OddSigning.edge_count_deviation_sq_le
#print "FLEET_AUDIT_466f677841c2c2715e1328a9c9aee688"
#print axioms _root_.MathFleet.W33.OddSigning.edge_count_le_odd_face
#print "FLEET_AUDIT_3cad0de6d6a02a41eb43b6c0627c6a7d"
#print axioms _root_.MathFleet.W33.EvenFaceBound.faceProduct_comm
#print "FLEET_AUDIT_c7ca4b1039e9ddd91fb40f3305cb3d62"
#print axioms _root_.MathFleet.W33.EvenFaceBound.faceProduct_flip_left
#print "FLEET_AUDIT_d4460e8f6f45a90220acfe0b21863134"
#print axioms _root_.MathFleet.W33.EvenFaceBound.faceProduct_flip_right
#print "FLEET_AUDIT_9964fece7d6de5c780c08a31fd89e062"
#print axioms _root_.MathFleet.W33.EvenFaceBound.evenPair_opposite
#print "FLEET_AUDIT_1844675b9e87653cc0f8f779f9b3af8b"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_opposite
#print "FLEET_AUDIT_7895195e3f6d1902ea6b61c3e2db509d"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_evenPair_opposite
#print "FLEET_AUDIT_465fe97f99ddb7622681f72bb4644b8c"
#print axioms _root_.MathFleet.W33.EvenFaceBound.evenPairCount_eq_twice
#print "FLEET_AUDIT_191060732d96f19190ef297f85cbb76e"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sign_pair_quadratic
#print "FLEET_AUDIT_aabf9c98901477752927c43f3e809755"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedFlip_pair_bound
#print "FLEET_AUDIT_43bb9360ee78738efe901dc967a193ba"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_evenPair_sq
#print "FLEET_AUDIT_b1d375401942034e685f87681940fb1f"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedCube_sum_sq_le_evenPairWeighted
#print "FLEET_AUDIT_e05ddd90154501bd6dc96ba2958d68ff"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedCube_sum_sq_le_evenFaces
#print "FLEET_AUDIT_0623d1912f4b3ef6ea9a4e40ac639d8b"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedCube_pairing_sq_le_evenFaces
#print "FLEET_AUDIT_a0056f17b55d7006d0f0bedd2c6dc082"
#print axioms _root_.MathFleet.W33.EvenFaceBound.total_signed_sum_sq_le_evenFaces
#print "FLEET_AUDIT_e47e3c88889899f4a52e4f1ce8182fd4"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_deviation_sq_le_evenFaces
#print "FLEET_AUDIT_d173f5fe0793f1af637e26259dfc3086"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_le_evenFaces
#print "FLEET_AUDIT_5ad61512cd3735f542a9669c4319091f"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_signed_row_sq_le
#print "FLEET_AUDIT_be48574d05fcb2512ac2478f3ae2f11b"
#print axioms _root_.MathFleet.W33.EvenFaceBound.total_signed_sum_sq_le_average_evenFaces
#print "FLEET_AUDIT_e235440ca47ebe1dbbb7f22fd4c734a7"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_deviation_sq_le_average_evenFaces
#print "FLEET_AUDIT_5cd79bdaa7ad419d7d7ad0810444be57"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_deviation_sq_le_average_budget
#print "FLEET_AUDIT_44d42833da968ff275dd47a2507596b0"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_le_average_evenFaces
#print "FLEET_AUDIT_d7a59dc8e7bff35e862f73cdf7c389be"
#print axioms _root_.MathFleet.W33.AsymptoticDensity.cubeDensity_sub_half_sq_le
#print "FLEET_AUDIT_2bac526c83c24fc03cd6f87a3bc93edb"
#print axioms _root_.MathFleet.W33.AsymptoticDensity.cubeDensity_tendsto_half_of_average_evenFaces_isLittleO
#print "FLEET_AUDIT_2b94d7eeb4b1bf386c7a0cb95a5ae8e0"
#print axioms _root_.MathFleet.W33.AsymptoticDensity.eventually_edge_count_lt_half_add_of_average_evenFaces_isLittleO
