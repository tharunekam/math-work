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
#print "FLEET_AUDIT_7b5f009cc19dad146fdf5efcf4a702ce"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_invol
#print "FLEET_AUDIT_a0a7c2d16833fd94d13e1227e42c6d99"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.flip_comm
#print "FLEET_AUDIT_4fb42b08af0a3d89a92d1769d0c19d56"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.sum_flip
#print "FLEET_AUDIT_8b901931c68e63923ca6b5b05e612bda"
#print axioms _root_.OMA.R_Erdos86_erdos_86_R2.sum_adj_dir_eq_sum_degree
#print "FLEET_AUDIT_b4eb0dbb8aac8976f28f9a3a7842c60a"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_sq
#print "FLEET_AUDIT_f72c7622ead8b7f5e54f041c6128aa28"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_pair_coeff
#print "FLEET_AUDIT_e36fec941a9ba1736da56334933d28ce"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_anticommute
#print "FLEET_AUDIT_6338bc01027964fb5bd747c4c4795af0"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sq_apply
#print "FLEET_AUDIT_8dec69d0d2873516199a4a2cb16d4192"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sq
#print "FLEET_AUDIT_6f1d4b212b52222cf6f4019a98b63c70"
#print axioms _root_.MathFleet.W33.OddSigning.signedFlip_pairing
#print "FLEET_AUDIT_0929268a2b62377298408ee720a407f4"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_pairing
#print "FLEET_AUDIT_f07abc11e657f1f61e8a32e38aa16eb9"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_sum_sq
#print "FLEET_AUDIT_a0df86b76e2b88f363957abfcb4dde1f"
#print axioms _root_.MathFleet.W33.OddSigning.signedCube_pairing_sq_le
#print "FLEET_AUDIT_e234a0d6059bc826ec1319055882a28b"
#print axioms _root_.MathFleet.W33.OddSigning.total_signed_sum_sq_le
#print "FLEET_AUDIT_98ca9df166f0776691a39b685f74ac3b"
#print axioms _root_.MathFleet.W33.OddSigning.edgeSign_symm
#print "FLEET_AUDIT_e288fae80a6a028d829c41c514c37f9b"
#print axioms _root_.MathFleet.W33.OddSigning.edgeSign_sq
#print "FLEET_AUDIT_953862bd75ea88b604ad1bb4d80f7933"
#print axioms _root_.MathFleet.W33.OddSigning.sum_edgeSign
#print "FLEET_AUDIT_22dc8107b3cb4e74270c5a205b937eb9"
#print axioms _root_.MathFleet.W33.OddSigning.edge_count_deviation_sq_le
#print "FLEET_AUDIT_4819892d1fe8b5852d3152dc95d746f2"
#print axioms _root_.MathFleet.W33.OddSigning.edge_count_le_odd_face
