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
    by_cases h : evenPair s v i j <;> norm_num [h]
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
        apply Finset.sum_congr rfl
        intro v _
        exact Finset.sum_comm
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
    change (0 : ℝ) < (Fintype.card (Cube n) : ℝ)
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
  have hscaled :
      N ^ 2 * (∑ i : Fin n, a i * signMean s i) ^ 2 ≤
        N ^ 2 * ((∑ i : Fin n, (a i) ^ 2) +
          ∑ i : Fin n, ∑ j : Fin n, a i * a j * evenFraction s i j) := by
    nlinarith only [hraw]
  exact le_of_mul_le_mul_left hscaled (pow_pos hN 2)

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


/-!
# Square-free graphs with direction-constant face curvature

The explicit curvature hypothesis allows either sign separately for each
coordinate pair, but requires that sign to be independent of the cube
translate. No assertion is made that arbitrary square-free graphs or
their edge-count maximizers have this property.
-/

namespace MathFleet.W33.DirectionalCurvature

open MathFleet.W33.OddSigning MathFleet.W33.EvenFaceBound
open scoped BigOperators Classical SimpleGraph

variable {n : ℕ}

def DirectionConstant (s : Fin n → Cube n → ℝ) : Prop :=
  ∀ (i j : Fin n), i ≠ j → ∀ (v w : Cube n),
    faceProduct s v i j = faceProduct s w i j

lemma edgeSign_eq_one_iff (H : SimpleGraph (Cube n)) (i : Fin n) (v : Cube n) :
    edgeSign H i v = 1 ↔ H.Adj v (flipCube v i) := by
  by_cases h : H.Adj v (flipCube v i) <;> norm_num [edgeSign, h]

lemma face_signs_not_all_one (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    ¬ (edgeSign H i v = 1 ∧ edgeSign H j (flipCube v i) = 1 ∧
       edgeSign H i (flipCube v j) = 1 ∧ edgeSign H j v = 1) := by
  rintro ⟨ha, hb, hc, hd⟩
  have ha' := (edgeSign_eq_one_iff H i v).mp ha
  have hb' := (edgeSign_eq_one_iff H j (flipCube v i)).mp hb
  have hc' := (edgeSign_eq_one_iff H i (flipCube v j)).mp hc
  have hd' := (edgeSign_eq_one_iff H j v).mp hd
  have hcomm : flipCube (flipCube v i) j = flipCube (flipCube v j) i :=
    OMA.R_Erdos86_erdos_86_R2.flip_comm v hij
  apply OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free H hfree v hij
  refine ⟨ha', hb', ?_, hd'.symm⟩
  simpa only [hcomm] using hc'.symm

lemma four_sign_sum_le (a b c d : ℝ)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (hd : d ^ 2 = 1)
    (hfull : ¬ (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1)) :
    a + b + c + d ≤ 2 * (if a * b * c * d = 1 then 0 else 1) := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hb with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hc with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hd with rfl | rfl <;>
    norm_num at hfull <;> norm_num

lemma edgeSign_face_sum_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    edgeSign H i v + edgeSign H j (flipCube v i) +
      edgeSign H i (flipCube v j) + edgeSign H j v ≤
        2 * (1 - (if evenPair (edgeSign H) v i j then (1 : ℝ) else 0)) := by
  have h := four_sign_sum_le (edgeSign H i v) (edgeSign H j (flipCube v i))
    (edgeSign H i (flipCube v j)) (edgeSign H j v)
    (edgeSign_sq H i v) (edgeSign_sq H j (flipCube v i))
    (edgeSign_sq H i (flipCube v j)) (edgeSign_sq H j v)
    (face_signs_not_all_one H hfree v hij)
  change edgeSign H i v + edgeSign H j (flipCube v i) +
    edgeSign H i (flipCube v j) + edgeSign H j v ≤
      2 * (if faceProduct (edgeSign H) v i j = 1 then 0 else 1) at h
  by_cases hp : faceProduct (edgeSign H) v i j = 1 <;>
    simpa [evenPair, hij, hp] using h

theorem signMean_add_le_odd_fraction (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) {i j : Fin n} (hij : i ≠ j) :
    signMean (edgeSign H) i + signMean (edgeSign H) j ≤
      1 - evenFraction (edgeSign H) i j := by
  let N : ℝ := Fintype.card (Cube n)
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card (Cube n) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hsum :
      2 * ((∑ v : Cube n, edgeSign H i v) + (∑ v : Cube n, edgeSign H j v)) ≤
        2 * (N - (∑ v : Cube n, if evenPair (edgeSign H) v i j then (1 : ℝ) else 0)) := by
    calc
      _ = ∑ v : Cube n,
          (edgeSign H i v + edgeSign H j (flipCube v i) +
            edgeSign H i (flipCube v j) + edgeSign H j v) := by
        simp only [Finset.sum_add_distrib]
        rw [OMA.R_Erdos86_erdos_86_R2.sum_flip i (fun v => edgeSign H j v),
          OMA.R_Erdos86_erdos_86_R2.sum_flip j (fun v => edgeSign H i v)]
        ring
      _ ≤ ∑ v : Cube n,
          2 * (1 - (if evenPair (edgeSign H) v i j then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun v _ => edgeSign_face_sum_le H hfree v hij
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib]
        simp [N]
  have hraw :
      (∑ v : Cube n, edgeSign H i v) + (∑ v : Cube n, edgeSign H j v) ≤
        N - (∑ v : Cube n, if evenPair (edgeSign H) v i j then (1 : ℝ) else 0) := by
    linarith
  calc
    _ = ((∑ v : Cube n, edgeSign H i v) + (∑ v : Cube n, edgeSign H j v)) / N := by
      simp only [signMean, add_div, N]
    _ ≤ (N - (∑ v : Cube n,
        if evenPair (edgeSign H) v i j then (1 : ℝ) else 0)) / N :=
      div_le_div_of_nonneg_right hraw hN.le
    _ = 1 - evenFraction (edgeSign H) i j := by
      rw [sub_div, div_self (ne_of_gt hN)]
      rfl

lemma evenFraction_zero_or_one (s : Fin n → Cube n → ℝ)
    (hconstant : DirectionConstant s) (i j : Fin n) :
    evenFraction s i j = 0 ∨ evenFraction s i j = 1 := by
  by_cases hij : i = j
  · subst j
    exact Or.inl (evenFraction_self s i)
  · let v0 : Cube n := fun _ => false
    have hN : (0 : ℝ) < Fintype.card (Cube n) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
    by_cases h0 : faceProduct s v0 i j = 1
    · right
      have hp (v : Cube n) : faceProduct s v i j = 1 :=
        (hconstant i j hij v v0).trans h0
      simp [evenFraction, evenPair, hij, hp, ne_of_gt hN]
    · left
      have hp (v : Cube n) : faceProduct s v i j ≠ 1 := by
        rw [hconstant i j hij v v0]
        exact h0
      simp [evenFraction, evenPair, hij, hp]

lemma evenFraction_eq_zero_of_positive_means (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (hconstant : DirectionConstant (edgeSign H)) {i j : Fin n}
    (hi : 0 < signMean (edgeSign H) i) (hj : 0 < signMean (edgeSign H) j) :
    evenFraction (edgeSign H) i j = 0 := by
  by_cases hij : i = j
  · subst j
    exact evenFraction_self (edgeSign H) i
  · rcases evenFraction_zero_or_one (edgeSign H) hconstant i j with h0 | h1
    · exact h0
    · have h := signMean_add_le_odd_fraction H hfree hij
      rw [h1] at h
      linarith

theorem total_signMean_le_sqrt_of_directionConstant (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (hconstant : DirectionConstant (edgeSign H)) :
    (∑ i : Fin n, signMean (edgeSign H) i) ≤ Real.sqrt (n : ℝ) := by
  let I : Finset (Fin n) := Finset.univ.filter (fun i => 0 < signMean (edgeSign H) i)
  have hI (i : Fin n) : i ∈ I ↔ 0 < signMean (edgeSign H) i := by simp [I]
  have hpair :
      (∑ i ∈ I, ∑ j ∈ I, if i < j then evenFraction (edgeSign H) i j else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have he := evenFraction_eq_zero_of_positive_means H hfree hconstant
      ((hI i).mp hi) ((hI j).mp hj)
    simp [he]
  have hbound := subset_sign_mean_sq_le (edgeSign H) (edgeSign_symm H) (edgeSign_sq H) I
  rw [hpair] at hbound
  simp only [mul_zero, add_zero] at hbound
  have hcard : I.card ≤ n := by
    calc
      I.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_card (Finset.subset_univ I)
      _ = n := by simp
  have hcardR : (I.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  have hboundN : (∑ i ∈ I, signMean (edgeSign H) i) ^ 2 ≤ (n : ℝ) :=
    hbound.trans hcardR
  have hnonneg : 0 ≤ ∑ i ∈ I, signMean (edgeSign H) i :=
    Finset.sum_nonneg fun i hi => ((hI i).mp hi).le
  have hsum_le : (∑ i ∈ I, signMean (edgeSign H) i) ≤ Real.sqrt (n : ℝ) := by
    apply (sq_le_sq₀ hnonneg (Real.sqrt_nonneg _)).mp
    rwa [Real.sq_sqrt (Nat.cast_nonneg n)]
  calc
    _ ≤ ∑ i : Fin n, if i ∈ I then signMean (edgeSign H) i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ I
      · simp [hi]
      · simp only [hi, if_false]
        exact le_of_not_gt (fun h => hi ((hI i).mpr h))
    _ = ∑ i ∈ I, signMean (edgeSign H) i := Finset.sum_ite_mem_eq I _
    _ ≤ Real.sqrt (n : ℝ) := hsum_le

lemma sum_signMean_edgeSign (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) :
    (∑ i : Fin n, signMean (edgeSign H) i) =
      (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (Fintype.card (Cube n) : ℝ)) /
        (Fintype.card (Cube n) : ℝ) := by
  unfold signMean
  rw [← Finset.sum_div, Finset.sum_comm, sum_edgeSign H hH]

theorem edge_count_le_directionConstant (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n)
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H)
    (hconstant : DirectionConstant (edgeSign H)) :
    (H.edgeSet.ncard : ℝ) ≤
      ((n : ℝ) + Real.sqrt (n : ℝ)) * (2 : ℝ) ^ n / 4 := by
  have h := total_signMean_le_sqrt_of_directionConstant H hfree hconstant
  rw [sum_signMean_edgeSign H hH] at h
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hdev := (div_le_iff₀ hN).mp h
  have hcard : Fintype.card (Cube n) = 2 ^ n := by
    simp [Cube, Fintype.card_pi, Fintype.card_bool]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at hdev
  linarith

end MathFleet.W33.DirectionalCurvature


/-!
# An unconditional finite curvature-variance constraint

This continuation retains the measured variance of the face sign product.
It does not assert that the variance tends to zero for unrestricted
square-free graph families. All powers in the cubic constraint are natural
powers; the proof uses two finite Cauchy inequalities and real square roots.
-/

namespace MathFleet.W33.DirectionalCurvature

open MathFleet.W33.OddSigning MathFleet.W33.EvenFaceBound
open scoped BigOperators Classical SimpleGraph

variable {n : ℕ}

noncomputable def positiveMean (s : Fin n → Cube n → ℝ) (i : Fin n) : ℝ :=
  max (signMean s i) 0

noncomputable def curvatureVariance (s : Fin n → Cube n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if i < j then evenFraction s i j * (1 - evenFraction s i j) else 0

lemma positiveMean_nonneg (s : Fin n → Cube n → ℝ) (i : Fin n) :
    0 ≤ positiveMean s i := le_max_right _ _

lemma curvatureVariance_nonneg (s : Fin n → Cube n → ℝ) :
    0 ≤ curvatureVariance s := by
  unfold curvatureVariance
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (evenFraction_nonneg s i j)
      (sub_nonneg.mpr (evenFraction_le_one s i j))
  · exact le_rfl

lemma sum_sq_cube_le_card_mul_sum_cube_sq (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i : Fin n, (x i) ^ 2) ^ 3 ≤
      (n : ℝ) * (∑ i : Fin n, (x i) ^ 3) ^ 2 := by
  let A : ℝ := ∑ i : Fin n, (x i) ^ 2
  let B : ℝ := ∑ i : Fin n, (x i) ^ 3
  let C : ℝ := ∑ i : Fin n, x i
  have hsqrt (i : Fin n) : (Real.sqrt (x i)) ^ 2 = x i := Real.sq_sqrt (hx i)
  have hleft :
      (∑ i : Fin n, (x i * Real.sqrt (x i)) * Real.sqrt (x i)) = A := by
    apply Finset.sum_congr rfl
    intro i _
    change (x i * Real.sqrt (x i)) * Real.sqrt (x i) = (x i) ^ 2
    calc
      _ = x i * (Real.sqrt (x i)) ^ 2 := by ring
      _ = (x i) ^ 2 := by rw [hsqrt]; ring
  have hfirst : (∑ i : Fin n, (x i * Real.sqrt (x i)) ^ 2) = B := by
    apply Finset.sum_congr rfl
    intro i _
    change (x i * Real.sqrt (x i)) ^ 2 = (x i) ^ 3
    rw [mul_pow, hsqrt]
    ring
  have hsecond : (∑ i : Fin n, (Real.sqrt (x i)) ^ 2) = C := by
    apply Finset.sum_congr rfl
    intro i _
    exact hsqrt i
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => x i * Real.sqrt (x i)) (fun i => Real.sqrt (x i))
  rw [hleft, hfirst, hsecond] at hcs1
  have hcs2 : C ^ 2 ≤ A * (n : ℝ) := by
    simpa only [C, A, mul_one, one_pow, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (fun _ => (1 : ℝ))
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hBC : 0 ≤ B * C := (sq_nonneg A).trans hcs1
  have hcs1sq : (A ^ 2) ^ 2 ≤ (B * C) ^ 2 :=
    (sq_le_sq₀ (sq_nonneg A) hBC).mpr hcs1
  have hcs2scaled := mul_le_mul_of_nonneg_left hcs2 (sq_nonneg B)
  have hprod : A * A ^ 3 ≤ A * ((n : ℝ) * B ^ 2) := by
    nlinarith only [hcs1sq, hcs2scaled]
  change A ^ 3 ≤ (n : ℝ) * B ^ 2
  by_cases hA0 : A = 0
  · simp only [hA0, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (Nat.cast_nonneg n) (sq_nonneg B)
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    exact le_of_mul_le_mul_left hprod hApos

lemma root_positiveMean_mul_mean (s : Fin n → Cube n → ℝ) (i : Fin n) :
    Real.sqrt (positiveMean s i) * signMean s i =
      (Real.sqrt (positiveMean s i)) ^ 3 := by
  by_cases hm : 0 ≤ signMean s i
  · simp only [positiveMean, max_eq_left hm]
    calc
      Real.sqrt (signMean s i) * signMean s i =
          Real.sqrt (signMean s i) * (Real.sqrt (signMean s i)) ^ 2 := by
        rw [Real.sq_sqrt hm]
      _ = _ := by ring
  · have hm' : signMean s i ≤ 0 := (lt_of_not_ge hm).le
    simp [positiveMean, max_eq_right hm']

lemma root_positiveMean_pair_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) {i j : Fin n} (hij : i ≠ j) :
    2 * Real.sqrt (positiveMean (edgeSign H) i) *
        Real.sqrt (positiveMean (edgeSign H) j) * evenFraction (edgeSign H) i j ≤
      evenFraction (edgeSign H) i j * (1 - evenFraction (edgeSign H) i j) := by
  have he0 := evenFraction_nonneg (edgeSign H) i j
  have he1 := evenFraction_le_one (edgeSign H) i j
  by_cases hi : 0 < signMean (edgeSign H) i
  · by_cases hj : 0 < signMean (edgeSign H) j
    · have hsi : (Real.sqrt (positiveMean (edgeSign H) i)) ^ 2 =
          signMean (edgeSign H) i := by
        simp only [positiveMean, max_eq_left hi.le, Real.sq_sqrt hi.le]
      have hsj : (Real.sqrt (positiveMean (edgeSign H) j)) ^ 2 =
          signMean (edgeSign H) j := by
        simp only [positiveMean, max_eq_left hj.le, Real.sq_sqrt hj.le]
      have hamgm :
          2 * Real.sqrt (positiveMean (edgeSign H) i) *
              Real.sqrt (positiveMean (edgeSign H) j) ≤
            signMean (edgeSign H) i + signMean (edgeSign H) j := by
        nlinarith [sq_nonneg (Real.sqrt (positiveMean (edgeSign H) i) -
          Real.sqrt (positiveMean (edgeSign H) j))]
      have hpair := hamgm.trans (signMean_add_le_odd_fraction H hfree hij)
      have hmul := mul_le_mul_of_nonneg_right hpair he0
      nlinarith only [hmul]
    · have hj' : signMean (edgeSign H) j ≤ 0 := le_of_not_gt hj
      simp only [positiveMean, max_eq_right hj', Real.sqrt_zero, mul_zero,
        zero_mul]
      exact mul_nonneg he0 (sub_nonneg.mpr he1)
  · have hi' : signMean (edgeSign H) i ≤ 0 := le_of_not_gt hi
    simp only [positiveMean, max_eq_right hi', Real.sqrt_zero, mul_zero,
      zero_mul]
    exact mul_nonneg he0 (sub_nonneg.mpr he1)

theorem sum_root_positiveMean_cube_sq_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) :
    (∑ i : Fin n, (Real.sqrt (positiveMean (edgeSign H) i)) ^ 3) ^ 2 ≤
      (∑ i : Fin n, positiveMean (edgeSign H) i) + curvatureVariance (edgeSign H) := by
  let a : Fin n → ℝ := fun i => Real.sqrt (positiveMean (edgeSign H) i)
  have ha : ∀ i, 0 ≤ a i := fun i => Real.sqrt_nonneg _
  have hmean :
      (∑ i : Fin n, a i * signMean (edgeSign H) i) =
        ∑ i : Fin n, (Real.sqrt (positiveMean (edgeSign H) i)) ^ 3 := by
    apply Finset.sum_congr rfl
    intro i _
    exact root_positiveMean_mul_mean (edgeSign H) i
  have hdiag : (∑ i : Fin n, (a i) ^ 2) =
      ∑ i : Fin n, positiveMean (edgeSign H) i := by
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt (positiveMean_nonneg (edgeSign H) i)
  have hpair :
      2 * (∑ i : Fin n, ∑ j : Fin n,
        if i < j then a i * a j * evenFraction (edgeSign H) i j else 0) ≤
        curvatureVariance (edgeSign H) := by
    unfold curvatureVariance
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i < j
    · simp only [hij, if_true]
      have h := root_positiveMean_pair_le H hfree (ne_of_lt hij)
      simpa only [a, mul_assoc] using h
    · simp [hij]
  have h := weighted_sign_mean_sq_le (edgeSign H) (edgeSign_symm H) (edgeSign_sq H) a ha
  rw [hmean, hdiag] at h
  linarith

theorem positiveMean_sum_cube_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) :
    (∑ i : Fin n, positiveMean (edgeSign H) i) ^ 3 ≤
      (n : ℝ) * ((∑ i : Fin n, positiveMean (edgeSign H) i) +
        curvatureVariance (edgeSign H)) := by
  have hpower := sum_sq_cube_le_card_mul_sum_cube_sq
    (fun i => Real.sqrt (positiveMean (edgeSign H) i)) (fun _ => Real.sqrt_nonneg _)
  have hsq :
      (∑ i : Fin n, (Real.sqrt (positiveMean (edgeSign H) i)) ^ 2) =
        ∑ i : Fin n, positiveMean (edgeSign H) i := by
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt (positiveMean_nonneg (edgeSign H) i)
  rw [hsq] at hpower
  exact hpower.trans (mul_le_mul_of_nonneg_left
    (sum_root_positiveMean_cube_sq_le H hfree) (Nat.cast_nonneg n))

end MathFleet.W33.DirectionalCurvature

/-!
Finite near-certificate estimate with an explicit curvature remainder.
This is the within-subcube half-density bound for a direction whose
edges are almost all present. No assumption that a global extremizer
has such a direction or certificate is made.
-/

namespace MathFleet.W33.CertificateDirection

open MathFleet.W33.OddSigning MathFleet.W33.DirectionalCurvature
open scoped BigOperators Classical SimpleGraph

variable {n : ℕ}

noncomputable def missingFraction (H : SimpleGraph (Cube n)) (i : Fin n) : ℝ :=
  (1 - signMean (edgeSign H) i) / 2

theorem missingFraction_eq_absent_frequency (H : SimpleGraph (Cube n)) (i : Fin n) :
    missingFraction H i =
      (∑ v : Cube n, if ¬ H.Adj v (flipCube v i) then (1 : ℝ) else 0) /
        (Fintype.card (Cube n) : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have hp (v : Cube n) :
      2 * (if ¬ H.Adj v (flipCube v i) then (1 : ℝ) else 0) = 1 - edgeSign H i v := by
    by_cases h : H.Adj v (flipCube v i) <;> norm_num [edgeSign, h]
  have hs : 2 * (∑ v : Cube n, if ¬ H.Adj v (flipCube v i) then (1 : ℝ) else 0) =
      (Fintype.card (Cube n) : ℝ) - ∑ v : Cube n, edgeSign H i v := by
    simp only [Finset.mul_sum, hp, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  unfold missingFraction signMean
  apply (div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) hN.ne').2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hN.ne']
  linarith only [hs]

theorem sum_signMean_add_incident_even_le (H : SimpleGraph (Cube n))
    (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) (i : Fin n) :
    (∑ j : Fin n, signMean (edgeSign H) j) + (∑ j : Fin n, evenFraction (edgeSign H) i j) ≤
      ((n : ℝ) - 1) - ((n : ℝ) - 2) * signMean (edgeSign H) i := by
  let m : Fin n → ℝ := signMean (edgeSign H)
  let e : Fin n → ℝ := evenFraction (edgeSign H) i
  have hp (j : Fin n) :
      m j + e j ≤ (1 - m i) + (if j = i then 2 * m i - 1 else 0) := by
    by_cases hji : j = i
    · subst j
      simp only [e, evenFraction_self, add_zero, if_true]
      linarith
    · have h := signMean_add_le_odd_fraction H hfree (Ne.symm hji)
      change m i + m j ≤ 1 - e j at h
      simp only [hji, if_false, add_zero]
      linarith
  calc
    _ = ∑ j : Fin n, (m j + e j) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ j : Fin n, ((1 - m i) + (if j = i then 2 * m i - 1 else 0)) :=
      Finset.sum_le_sum fun j _ => hp j
    _ = _ := by
      rw [Finset.sum_add_distrib]
      simp [nsmul_eq_mul, m] <;> ring

theorem edge_count_le_near_certificate_with_remainder (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) (i : Fin n) :
    4 * (H.edgeSet.ncard : ℝ) ≤ (Fintype.card (Cube n) : ℝ) *
      ((n : ℝ) + 1 + 2 * ((n : ℝ) - 2) * missingFraction H i -
        ∑ j : Fin n, evenFraction (edgeSign H) i j) := by
  have hN : (0 : ℝ) < Fintype.card (Cube n) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  have h := sum_signMean_add_incident_even_le H hfree i
  rw [sum_signMean_edgeSign H hH] at h
  have hd :
      (4 * (H.edgeSet.ncard : ℝ) - (n : ℝ) * (Fintype.card (Cube n) : ℝ)) /
          (Fintype.card (Cube n) : ℝ) ≤
        ((n : ℝ) - 1) - ((n : ℝ) - 2) * signMean (edgeSign H) i -
          ∑ j : Fin n, evenFraction (edgeSign H) i j := by linarith only [h]
  have hraw := (div_le_iff₀ hN).mp hd
  unfold missingFraction
  nlinarith only [hraw]

theorem edge_count_le_near_certificate (H : SimpleGraph (Cube n))
    (hH : H ≤ SimpleGraph.hypercube n) (hfree : ¬ SimpleGraph.cycleGraph 4 ⊑ H) (i : Fin n) :
    4 * (H.edgeSet.ncard : ℝ) ≤ (Fintype.card (Cube n) : ℝ) *
      ((n : ℝ) + 1 + 2 * ((n : ℝ) - 2) * missingFraction H i) := by
  have h := edge_count_le_near_certificate_with_remainder H hH hfree i
  have he : 0 ≤ ∑ j : Fin n, evenFraction (edgeSign H) i j :=
    Finset.sum_nonneg fun j _ => evenFraction_nonneg (edgeSign H) i j
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ he) (Nat.cast_nonneg _))

end MathFleet.W33.CertificateDirection
#print "FLEET_AUDIT_bca8d7f6d46b949fab7fcd3034f9ef45"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_invol
#print "FLEET_AUDIT_2ebbfd7a7d3e1a419011cfb3bde29388"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_comm
#print "FLEET_AUDIT_8af5d295944477342a0fc705dd3e1e8a"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.sum_flip
#print "FLEET_AUDIT_3804d86f500bfa43b219b145530d0bd0"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree
#print "FLEET_AUDIT_0949c24b65befb6177d70ce6e48fcfa6"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_sq
#print "FLEET_AUDIT_127c5361e76e6e457500f58cca7dd46d"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_pair_coeff
#print "FLEET_AUDIT_b08b1417c5d025e255b53411bbe4e09c"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_anticommute
#print "FLEET_AUDIT_3099e229c0ba2463a9ffe16d5e66c9b6"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sq_apply
#print "FLEET_AUDIT_54b9abc2f6e74c8169a6f4f761323003"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sq
#print "FLEET_AUDIT_c5e50025b988e43426111465b742c711"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_pairing
#print "FLEET_AUDIT_5f9cc6ff12a28f3a71ae058bbc1ead4f"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_pairing
#print "FLEET_AUDIT_6742d5bedeca7d67bb76aeaa485281a7"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sum_sq
#print "FLEET_AUDIT_29ed343e3eee64428fd8aae7c48bf7a2"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_pairing_sq_le
#print "FLEET_AUDIT_827da640d8e7d22ce16fe8fe47de3e28"
#print axioms _root_.MathFleet.W33.OddSigning.total_signed_sum_sq_le
#print "FLEET_AUDIT_e7a1e4fab5701d8e7846fb3aad3df87d"
#print axioms _root_.MathFleet.W33.OddSigning.edgeSign_symm
#print "FLEET_AUDIT_5cf199e00f6c9b098d21f5452cbdd622"
#print axioms _root_.MathFleet.W33.OddSigning.edgeSign_sq
#print "FLEET_AUDIT_c4361780f21568f0fa1b57918fb06b8f"
#print axioms _root_.MathFleet.W33.OddSigning.sum_edgeSign
#print "FLEET_AUDIT_8d7c76026b390fb2348b2c78daf0f5c3"
#print axioms _root_.MathFleet.W33.OddSigning.edge_count_deviation_sq_le
#print "FLEET_AUDIT_28f1d3b6291f4e6fd8750d4f69910697"
#print axioms _root_.MathFleet.W33.OddSigning.edge_count_le_odd_face
#print "FLEET_AUDIT_a37d85db297027632999896c78f91e79"
#print axioms _root_.MathFleet.W33.EvenFaceBound.faceProduct_comm
#print "FLEET_AUDIT_dc6e22082772ffab0150f6939cb6e3bc"
#print axioms _root_.MathFleet.W33.EvenFaceBound.faceProduct_flip_left
#print "FLEET_AUDIT_a6a8e9c0435f3b1118e3e10584a70052"
#print axioms _root_.MathFleet.W33.EvenFaceBound.faceProduct_flip_right
#print "FLEET_AUDIT_1352c407ee675d0627f017681cbd48a4"
#print axioms _root_.MathFleet.W33.EvenFaceBound.evenPair_opposite
#print "FLEET_AUDIT_9469ea03189595beb72530b988a2da6c"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_opposite
#print "FLEET_AUDIT_4645348c899b108e9ac25a6e944d6943"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_evenPair_opposite
#print "FLEET_AUDIT_e4bd928caaa76f4b86695ff06b673cb6"
#print axioms _root_.MathFleet.W33.EvenFaceBound.evenPairCount_eq_twice
#print "FLEET_AUDIT_bedd5fa53a527b8c0691bc1100ca2c6a"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sign_pair_quadratic
#print "FLEET_AUDIT_c5b758a01a60b4efb13b7ef51932d5c1"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedFlip_pair_bound
#print "FLEET_AUDIT_600bd34fc349226868c2930fa9d69181"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_evenPair_sq
#print "FLEET_AUDIT_7ae3e9b076a08eb90ec9e7c76bd5af7a"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedCube_sum_sq_le_evenPairWeighted
#print "FLEET_AUDIT_7b1754900f6a4cce6640d36707b93ecf"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedCube_sum_sq_le_evenFaces
#print "FLEET_AUDIT_bafcbbba51ecf8e40056a12b54153f57"
#print axioms _root_.MathFleet.W33.EvenFaceBound.signedCube_pairing_sq_le_evenFaces
#print "FLEET_AUDIT_67fb043ab5443bed14bdd405beb3d0ab"
#print axioms _root_.MathFleet.W33.EvenFaceBound.total_signed_sum_sq_le_evenFaces
#print "FLEET_AUDIT_9ef87c9117ce13662a6f4534f5ae3fb5"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_deviation_sq_le_evenFaces
#print "FLEET_AUDIT_369974ca52e717476c14960da8fe8caf"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_le_evenFaces
#print "FLEET_AUDIT_21c5a954f7e6a630cb4c2e09f4dd6bea"
#print axioms _root_.MathFleet.W33.EvenFaceBound.sum_signed_row_sq_le
#print "FLEET_AUDIT_6f0fde4a2bcaffe2b03c45f910053bb3"
#print axioms _root_.MathFleet.W33.EvenFaceBound.total_signed_sum_sq_le_average_evenFaces
#print "FLEET_AUDIT_d2704ee8b48d7633b11d8ab8b6548325"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_deviation_sq_le_average_evenFaces
#print "FLEET_AUDIT_5a551cc3f7d80ac96ee3865381687e9e"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_deviation_sq_le_average_budget
#print "FLEET_AUDIT_fdcd3c1352382b8e0444b221cfd5d810"
#print axioms _root_.MathFleet.W33.EvenFaceBound.edge_count_le_average_evenFaces
#print "FLEET_AUDIT_b437b829b21f2aea2d0250f2ae4c5614"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.four_cycle
#print "FLEET_AUDIT_2a0baf731815fc01b72fcce2bb146a12"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.no_square_of_c4_free
#print "FLEET_AUDIT_6c8de5db6fe5c2f23b7c3093e640a52e"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.evenFraction_nonneg
#print "FLEET_AUDIT_c7a5954e695f52855d0c417776d6e451"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.evenFraction_le_one
#print "FLEET_AUDIT_4ce4480bec401e29d8ed6ac1468f87ef"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.evenFraction_self
#print "FLEET_AUDIT_e1bc79f0158ac737b7d35e4ccb2d4962"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.evenFraction_comm
#print "FLEET_AUDIT_3d9b31fe1f355e7c7f4e031f6a8c9c2b"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.sign_correlation_le
#print "FLEET_AUDIT_f2260926183b90b10340f76da985a49e"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.weighted_sign_row_sq_le
#print "FLEET_AUDIT_267cae5670e4e2cc18b44f59a2bccfd0"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.weighted_sign_mean_sq_le_ordered
#print "FLEET_AUDIT_a6ee032339ddb4105e0157d81d0aed35"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.weighted_evenFraction_eq_twice
#print "FLEET_AUDIT_7e661894f1ddeb2bf2cd41f78190981f"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.weighted_sign_mean_sq_le
#print "FLEET_AUDIT_449ae12bcb1b4872db4d7dc663158200"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.subset_sign_mean_sq_le
#print "FLEET_AUDIT_dfc30f7953814862c8a8b8b05d7f35b8"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.edgeSign_eq_one_iff
#print "FLEET_AUDIT_47f75db4a21be7d320db3861f36698d2"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.face_signs_not_all_one
#print "FLEET_AUDIT_d17be7ac10100feace5b10aa37428188"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.four_sign_sum_le
#print "FLEET_AUDIT_de6beb79e954966f9b149da3ed7505bb"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.edgeSign_face_sum_le
#print "FLEET_AUDIT_663305b0c0eadb60d29d44a2af7708dd"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.signMean_add_le_odd_fraction
#print "FLEET_AUDIT_7c7828ee92b12c76f9ab853d117ee6d8"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.evenFraction_zero_or_one
#print "FLEET_AUDIT_1fceb97894f7b213dafd4b890cc7e6dd"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.evenFraction_eq_zero_of_positive_means
#print "FLEET_AUDIT_5a57d7007657575c04d3eb9d272ffceb"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.total_signMean_le_sqrt_of_directionConstant
#print "FLEET_AUDIT_ab0f2a9ee9fca3f6017e5d0e4e1ee3d0"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.sum_signMean_edgeSign
#print "FLEET_AUDIT_3443f227589f627a244b0b46cc8bc9e7"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.edge_count_le_directionConstant
#print "FLEET_AUDIT_eddd2f0603c89a739edffcf2a89de59a"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.positiveMean_nonneg
#print "FLEET_AUDIT_c5173ed3ba0a947cc3b9c154ed7285bc"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.curvatureVariance_nonneg
#print "FLEET_AUDIT_5349a2772aa5c82274f50c8890018f10"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.sum_sq_cube_le_card_mul_sum_cube_sq
#print "FLEET_AUDIT_a5b117d3a8052c1196085a5ce2986734"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.root_positiveMean_mul_mean
#print "FLEET_AUDIT_21785dd26844e9a2e76ba9f03acf8709"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.root_positiveMean_pair_le
#print "FLEET_AUDIT_1e36974b6710743a6a49a246bae041e4"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.sum_root_positiveMean_cube_sq_le
#print "FLEET_AUDIT_1d5c5bdb7bca04afd806826b08a331ae"
#print axioms _root_.MathFleet.W33.DirectionalCurvature.positiveMean_sum_cube_le
#print "FLEET_AUDIT_a66c86a6fe66cc69e12abdb0d2d789cd"
#print axioms _root_.MathFleet.W33.CertificateDirection.missingFraction_eq_absent_frequency
#print "FLEET_AUDIT_a1dc8f267d59b9a2ee9ca66cf995458c"
#print axioms _root_.MathFleet.W33.CertificateDirection.sum_signMean_add_incident_even_le
#print "FLEET_AUDIT_e3ce6cf9d1caf5674cd39b418da2c8b8"
#print axioms _root_.MathFleet.W33.CertificateDirection.edge_count_le_near_certificate_with_remainder
#print "FLEET_AUDIT_55bbbe4483faa5bf40d8fd114f602a41"
#print axioms _root_.MathFleet.W33.CertificateDirection.edge_count_le_near_certificate
