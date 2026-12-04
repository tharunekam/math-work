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
# Weighted directional means of a signed cube

The weights are nonnegative and indexed by directions, not vertices.
The paired-face correlation estimate has no square-free hypothesis.
The diagonal of `evenFraction` is zero because `evenPair` excludes it.
Off the diagonal it is exactly the fraction of parallel faces whose
four edge signs have product one.
-/

namespace MathFleet.W33.DirectionalCurvature

open MathFleet.W33.OddSigning MathFleet.W33.EvenFaceBound
open scoped BigOperators Classical

variable {n : ℕ}

noncomputable def signMean (s : Fin n → Cube n → ℝ) (i : Fin n) : ℝ :=
  (∑ v : Cube n, s i v) / (Fintype.card (Cube n) : ℝ)

noncomputable def evenFraction (s : Fin n → Cube n → ℝ) (i j : Fin n) : ℝ :=
  (∑ v : Cube n, if evenPair s v i j then (1 : ℝ) else 0) /
    (Fintype.card (Cube n) : ℝ)

lemma evenFraction_nonneg (s : Fin n → Cube n → ℝ) (i j : Fin n) :
    0 ≤ evenFraction s i j := by
  unfold evenFraction
  positivity

lemma evenFraction_le_one (s : Fin n → Cube n → ℝ) (i j : Fin n) :
    evenFraction s i j ≤ 1 := by
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  unfold evenFraction
  apply (div_le_iff₀ hN).2
  calc
    (∑ v : Cube n, if evenPair s v i j then (1 : ℝ) else 0) ≤
        ∑ _v : Cube n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      split_ifs <;> norm_num
    _ = 1 * (Fintype.card (Cube n) : ℝ) := by simp

lemma evenFraction_self (s : Fin n → Cube n → ℝ) (i : Fin n) :
    evenFraction s i i = 0 := by
  simp [evenFraction, evenPair]

lemma evenFraction_comm (s : Fin n → Cube n → ℝ) (i j : Fin n) :
    evenFraction s i j = evenFraction s j i := by
  unfold evenFraction
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  have hp : evenPair s v i j ↔ evenPair s v j i := by
    unfold evenPair
    rw [faceProduct_comm s v i j]
    exact and_congr ne_comm Iff.rfl
  simp only [hp]

lemma sign_correlation_le (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) (i j : Fin n) :
    (∑ v : Cube n, s i v * s j v) ≤
      (if i = j then (Fintype.card (Cube n) : ℝ) else 0) +
        ∑ v : Cube n, if evenPair s v i j then (1 : ℝ) else 0 := by
  have hi :
      (∑ v : Cube n, signedFlip s i (signedFlip s j (fun _ => 1)) v) =
        ∑ v : Cube n, s i v * s j v := by
    simpa only [signedFlip, mul_one, one_mul] using
      (signedFlip_pairing s hsym i (fun _ => 1) (fun v => s j v)).symm
  have hj :
      (∑ v : Cube n, signedFlip s j (signedFlip s i (fun _ => 1)) v) =
        ∑ v : Cube n, s i v * s j v := by
    calc
      _ = ∑ v : Cube n, s j v * s i v := by
        simpa only [signedFlip, mul_one, one_mul] using
          (signedFlip_pairing s hsym j (fun _ => 1) (fun v => s i v)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        ring
  have hdiag :
      (∑ _v : Cube n, if i = j then (2 : ℝ) else 0) =
        2 * (if i = j then (Fintype.card (Cube n) : ℝ) else 0) := by
    by_cases hij : i = j <;> simp [hij] <;> ring
  have heven :
      (∑ v : Cube n, if evenPair s v i j then (1 : ℝ) + 1 else 0) =
        2 * ∑ v : Cube n, if evenPair s v i j then (1 : ℝ) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : evenPair s v i j <;> simp [h]
  have hsum := Finset.sum_le_sum (fun (v : Cube n) (_ : v ∈ Finset.univ) =>
    signedFlip_pair_bound s hsym hsq (fun _ => 1) v i j)
  simp only [one_mul, mul_one, one_pow, Finset.sum_add_distrib] at hsum
  rw [hi, hj, hdiag, heven] at hsum
  linarith

theorem weighted_sign_row_sq_le (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ v : Cube n, (∑ i : Fin n, a i * s i v) ^ 2) ≤
      (Fintype.card (Cube n) : ℝ) * (∑ i : Fin n, (a i) ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n,
          a i * a j * (∑ v : Cube n, if evenPair s v i j then (1 : ℝ) else 0) := by
  have hexpand :
      (∑ v : Cube n, (∑ i : Fin n, a i * s i v) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          a i * a j * (∑ v : Cube n, s i v * s j v) := by
    calc
      _ = ∑ v : Cube n, ∑ i : Fin n, ∑ j : Fin n,
          (a i * s i v) * (a j * s j v) := by
        simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ v : Cube n,
          (a i * s i v) * (a j * s j v) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
  have hdiag :
      (∑ i : Fin n, ∑ j : Fin n,
        a i * a j * (if i = j then (Fintype.card (Cube n) : ℝ) else 0)) =
        (Fintype.card (Cube n) : ℝ) * ∑ i : Fin n, (a i) ^ 2 := by
    calc
      _ = ∑ i : Fin n, a i * a i * (Fintype.card (Cube n) : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [mul_ite]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        a i * a j * (∑ v : Cube n, s i v * s j v) := hexpand
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, a i * a j *
        ((if i = j then (Fintype.card (Cube n) : ℝ) else 0) +
          ∑ v : Cube n, if evenPair s v i j then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (sign_correlation_le s hsym hsq i j)
        (mul_nonneg (ha i) (ha j))
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hdiag]

theorem weighted_sign_mean_sq_le_ordered (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin n, a i * signMean s i) ^ 2 ≤
      (∑ i : Fin n, (a i) ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, a i * a j * evenFraction s i j := by
  let N : ℝ := Fintype.card (Cube n)
  have hN : 0 < N := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hmean :
      (∑ v : Cube n, ∑ i : Fin n, a i * s i v) =
        N * ∑ i : Fin n, a i * signMean s i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    change a i * (∑ v : Cube n, s i v) =
      N * (a i * ((∑ v : Cube n, s i v) / N))
    field_simp [ne_of_gt hN] <;> ring
  have heven :
      N * (∑ i : Fin n, ∑ j : Fin n, a i * a j * evenFraction s i j) =
        ∑ i : Fin n, ∑ j : Fin n,
          a i * a j * (∑ v : Cube n, if evenPair s v i j then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change N * (a i * a j *
      ((∑ v : Cube n, if evenPair s v i j then (1 : ℝ) else 0) / N)) = _
    field_simp [ne_of_gt hN] <;> ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Cube n => (1 : ℝ)) (fun v => ∑ i : Fin n, a i * s i v)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hcs
  have hraw := hcs.trans (mul_le_mul_of_nonneg_left
    (weighted_sign_row_sq_le s hsym hsq a ha) hN.le)
  rw [hmean, ← heven] at hraw
  change (N * (∑ i : Fin n, a i * signMean s i)) ^ 2 ≤
    N * (N * (∑ i : Fin n, (a i) ^ 2) +
      N * (∑ i : Fin n, ∑ j : Fin n, a i * a j * evenFraction s i j)) at hraw
  apply (mul_le_mul_left (pow_pos hN 2)).mp
  nlinarith only [hraw]

lemma weighted_evenFraction_eq_twice (s : Fin n → Cube n → ℝ) (a : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, a i * a j * evenFraction s i j) =
      2 * ∑ i : Fin n, ∑ j : Fin n,
        if i < j then a i * a j * evenFraction s i j else 0 := by
  have hpoint (i j : Fin n) :
      a i * a j * evenFraction s i j =
        (if i < j then a i * a j * evenFraction s i j else 0) +
        (if j < i then a i * a j * evenFraction s i j else 0) := by
    rcases lt_trichotomy i j with hlt | heq | hgt
    · simp [hlt, not_lt_of_ge (le_of_lt hlt)]
    · subst j
      simp [evenFraction_self]
    · simp [hgt, not_lt_of_ge (le_of_lt hgt)]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n,
        if j < i then a i * a j * evenFraction s i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then a i * a j * evenFraction s i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp only [hij, if_true]
      rw [evenFraction_comm s j i]
      ring
    · simp [hij]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n,
        ((if i < j then a i * a j * evenFraction s i j else 0) +
         (if j < i then a i * a j * evenFraction s i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact hpoint i j
    _ = (∑ i : Fin n, ∑ j : Fin n,
        if i < j then a i * a j * evenFraction s i j else 0) +
        (∑ i : Fin n, ∑ j : Fin n,
          if j < i then a i * a j * evenFraction s i j else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = _ := by rw [hswap]; ring

theorem weighted_sign_mean_sq_le (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1)
    (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin n, a i * signMean s i) ^ 2 ≤
      (∑ i : Fin n, (a i) ^ 2) +
        2 * ∑ i : Fin n, ∑ j : Fin n,
          if i < j then a i * a j * evenFraction s i j else 0 := by
  simpa only [weighted_evenFraction_eq_twice] using
    weighted_sign_mean_sq_le_ordered s hsym hsq a ha

theorem subset_sign_mean_sq_le (s : Fin n → Cube n → ℝ)
    (hsym : ∀ i v, s i (flipCube v i) = s i v)
    (hsq : ∀ i v, (s i v) ^ 2 = 1) (I : Finset (Fin n)) :
    (∑ i ∈ I, signMean s i) ^ 2 ≤ (I.card : ℝ) +
      2 * ∑ i ∈ I, ∑ j ∈ I, if i < j then evenFraction s i j else 0 := by
  let a : Fin n → ℝ := fun i => if i ∈ I then 1 else 0
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    dsimp only [a]
    split_ifs <;> norm_num
  have hmean : (∑ i : Fin n, a i * signMean s i) = ∑ i ∈ I, signMean s i := by
    simp [a, ite_mul]
  have hsqsum : (∑ i : Fin n, (a i) ^ 2) = (I.card : ℝ) := by
    simp [a, ite_pow, Finset.sum_ite_mem_eq]
  have hpair :
      (∑ i : Fin n, ∑ j : Fin n,
        if i < j then a i * a j * evenFraction s i j else 0) =
        ∑ i ∈ I, ∑ j ∈ I, if i < j then evenFraction s i j else 0 := by
    calc
      _ = ∑ i : Fin n, if i ∈ I then
          (∑ j : Fin n, if j ∈ I then
            (if i < j then evenFraction s i j else 0) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ I
        · simp only [hi, if_true]
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ I <;> by_cases hij : i < j <;> simp [a, hi, hj, hij]
        · simp [a, hi]
      _ = _ := by simp only [Finset.sum_ite_mem_eq]
  have h := weighted_sign_mean_sq_le s hsym hsq a ha
  rwa [hmean, hsqsum, hpair] at h

end MathFleet.W33.DirectionalCurvature
#print "FLEET_AUDIT_c0dbacee3bb1e82093f93f828c418484"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_invol
#print "FLEET_AUDIT_35e97f03dcbc8dbeb7a3b3dc5e1eed73"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_comm
#print "FLEET_AUDIT_b6d75c907ca3d04ef2886021115ba716"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.sum_flip
#print "FLEET_AUDIT_a77cc396fa4f6b3632b6e50fa157d7c8"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree
#print "FLEET_AUDIT_e4138f01d41effbf190dae742b7bbbd4"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_sq
#print "FLEET_AUDIT_cf7842276cb4f6704082d434eebb1bd5"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_pair_coeff
#print "FLEET_AUDIT_b71eba3398ba8c3e33c9e69d9ba30cd5"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_anticommute
#print "FLEET_AUDIT_9bb10eb707345f2860b878a563f527f8"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sq_apply
#print "FLEET_AUDIT_947d17eb9a4c25cf037ab6d27976754b"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sq
#print "FLEET_AUDIT_06e958ea7bb0f41529068f3664959cab"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_pairing
#print "FLEET_AUDIT_3113036ae304494179071a0863b8de5a"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_pairing
#print "FLEET_AUDIT_8ac7acf76a63a6c20d1c84bb58feec41"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sum_sq
#print "FLEET_AUDIT_c94be919ceb0a624bb745e7051db70c7"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_pairing_sq_le
#print "FLEET_AUDIT_2007919a9f0ce6c0c2e3d6a78b5493be"
#print axioms _root_.MathFleet.W33.OddSigning.total_signed_sum_sq_le
#print "FLEET_AUDIT_b28558d1977541bf445b8521768a74fd"
#print axioms _root_.MathFleet.W33.OddSigning.edgeSign_symm
#print "FLEET_AUDIT_b9e2c2349cd38c5e7e771164e1ba5841"
#print axioms _root_.MathFleet.W33.OddSigning.edgeSign_sq
#print "FLEET_AUDIT_21305769f0cc0f6ad0e5ea2589977f7d"
#print axioms _root_.MathFleet.W33.OddSigning.sum_edgeSign
#print "FLEET_AUDIT_c290be1c93ef0e75f35c8b011c4f62ff"
#print axioms _root_.MathFleet.W33.OddSigning.edge_count_deviation_sq_le
#print "FLEET_AUDIT_df17b28d392d6435308196350c266ea9"
#print axioms _root_.MathFleet.W33.OddSigning.edge_count_le_odd_face
#print "FLEET_AUDIT_03b0ed85f30b0f2405abe6138ef38c8c"
#print axioms _root_.MathFleet.W33.EvenFaceBound.faceProduct_comm
#print "FLEET_AUDIT_c8cb46f146cda2fe2435259c2a238de6"
#print axioms _root_.MathFleet.W33.EvenFaceBound.faceProduct_flip_left
#print "FLEET_AUDIT_79ea70081e956399f3c6a36177693833"
#print axioms _root_.MathFleet.W33.EvenFaceBound.faceProduct_flip_right
#print "FLEET_AUDIT_97bee02d46c28f986fd77f167a0a257f"
#print axioms _root_.MathFleet.W33.EvenFaceBound.evenPair_opposite
#print "FLEET_AUDIT_212656c8feee73e021873776b54f1239"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_opposite
#print "FLEET_AUDIT_5574ca62c44ae95e719c9637f684b134"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_evenPair_opposite
#print "FLEET_AUDIT_98dc2a3d647ffa49af5cb84720c8e4da"
#print axioms _root_.MathFleet.W33.EvenFaceBound.evenPairCount_eq_twice
#print "FLEET_AUDIT_01436a64dd6a671143cd0313a027ac85"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sign_pair_quadratic
#print "FLEET_AUDIT_40c1a7ea85ebccde20fc18575298385b"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedFlip_pair_bound
#print "FLEET_AUDIT_1f144f29e46cfe99ded3515874aceff3"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_evenPair_sq
#print "FLEET_AUDIT_49059fa948eb884cfc3b84dd79bddeba"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedCube_sum_sq_le_evenPairWeighted
#print "FLEET_AUDIT_12b2d11e142aa558aec657f95d27ea89"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedCube_sum_sq_le_evenFaces
#print "FLEET_AUDIT_970681f534f9d2b264de78f7df809465"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedCube_pairing_sq_le_evenFaces
#print "FLEET_AUDIT_5d6cc3d310ddeb2eb42c8164bdb116ff"
#print axioms _root_.MathFleet.W33.EvenFaceBound.total_signed_sum_sq_le_evenFaces
#print "FLEET_AUDIT_dd81d57292547ff2379662b1fac009d6"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_deviation_sq_le_evenFaces
#print "FLEET_AUDIT_d8925b22103547813affab4f2aaab416"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_le_evenFaces
#print "FLEET_AUDIT_36f6e3e944aa0710475050bc7a4d758c"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_signed_row_sq_le
#print "FLEET_AUDIT_75ab07e0046b57fa6213141bf21d4637"
#print axioms _root_.MathFleet.W33.EvenFaceBound.total_signed_sum_sq_le_average_evenFaces
#print "FLEET_AUDIT_c88f1c1e0a86910822efdacb0ac1454b"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_deviation_sq_le_average_evenFaces
#print "FLEET_AUDIT_e77111c02d0da609ee6dc73e50058234"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_deviation_sq_le_average_budget
#print "FLEET_AUDIT_7af2404f0fef99a6800cbefb7f1989d7"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_le_average_evenFaces
#print "FLEET_AUDIT_579c4cc1040c1b56bfe318f7a21d04d6"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.evenFraction_nonneg
#print "FLEET_AUDIT_a0b2de5f4cf761e8587a24162d0f92ff"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.evenFraction_le_one
#print "FLEET_AUDIT_f6050d9ba44f22cf9f1c9b1cf9510955"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.evenFraction_self
#print "FLEET_AUDIT_b6fa1c8b4ce645f3e9562af87016e4f2"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.evenFraction_comm
#print "FLEET_AUDIT_722b7889cee6b742432a7c96b4953bf1"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.sign_correlation_le
#print "FLEET_AUDIT_66becf7c43203edeca0ac40c88b03b42"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.weighted_sign_row_sq_le
#print "FLEET_AUDIT_6d84ea09d4e2fb64e6148a828223667d"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.weighted_sign_mean_sq_le_ordered
#print "FLEET_AUDIT_95749f8bea4a7711bfcb3c8e37f4f6c5"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.weighted_evenFraction_eq_twice
#print "FLEET_AUDIT_df917a144fdd968374e0cc93e7541262"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.weighted_sign_mean_sq_le
#print "FLEET_AUDIT_247387da2470e5cf13aa5aeee27eaf54"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.subset_sign_mean_sq_le
