import W69UniformCap
import W96PrefixTail
import W96RankPrefix

/-! The critical Sidon conjecture restricted to sequences extending any given
finite increasing Sidon prefix. The tail embedding has dilation at most four. -/

namespace W96PrescribedPrefix

private def appendTail {l : ℕ} (p : Fin l → ℕ) (g : ℕ → ℕ) (i : ℕ) : ℕ :=
  if h : i < l then p ⟨i, h⟩ else g (i - l)

private theorem strict_append {l : ℕ} {p : Fin l → ℕ} {g : ℕ → ℕ}
    (hp : StrictMono p) (hg : StrictMono g) (space : ∀ i, p i < g 0) :
    StrictMono (appendTail p g) := by
  intro i j hij
  by_cases hj : j < l
  · have hi : i < l := by omega
    simp only [appendTail, dif_pos hi, dif_pos hj]
    exact hp (show (⟨i, hi⟩ : Fin l) < ⟨j, hj⟩ from hij)
  · by_cases hi : i < l
    · simp only [appendTail, dif_pos hi, dif_neg hj]
      exact lt_of_lt_of_le (space _) (hg.monotone (Nat.zero_le _))
    · simp only [appendTail, dif_neg hi, dif_neg hj]
      exact hg (by omega)

/-- Every increasing Sidon sequence embeds, after a finite truncation, behind
any admissible finite prefix, with a tail bounded coordinatewise by four times
the original plus a constant. -/
theorem embed_after_prefix {l : ℕ} (p : Fin l → ℕ)
    (hp : StrictMono p) (hs : IsSidon (Set.range p)) {a : ℕ → ℕ}
    (ha : StrictMono a) (hA : IsSidon (Set.range a)) :
    ∃ (b : ℕ → ℕ) (q C : ℕ), StrictMono b ∧ IsSidon (Set.range b) ∧
      (∀ i : Fin l, b i.val = p i) ∧ ∀ n, b (l + n) ≤ 4 * a (q + n) + C := by
  let B := Finset.univ.sup p
  have old (i : Fin l) : p i ≤ B := Finset.le_sup (f := p) (s := Finset.univ) (Finset.mem_univ i)
  let m := 6 * B + 3
  let K := 3 * m + 6 * B
  let r := m + 2 * B
  have large : 2 * B + 2 < m := by dsimp [m]; omega
  obtain ⟨N, hN⟩ := W96PrefixTail.exists_sidon_encoded_tail hs hA
    (fun _ ⟨i, hi⟩ => hi ▸ old i) large
  let g := fun n => W96DigitEmbedding.phi m K r (a (N + n))
  let b := appendTail p g
  have ord : StrictMono (W96DigitEmbedding.phi m K r) :=
    W96DigitEmbedding.strictMono_phi (by dsimp [K]; omega)
  have hg : StrictMono g := fun _ _ hij => ord (ha (Nat.add_lt_add_left hij N))
  have above (i : Fin l) : p i < g 0 := by
    have h := old i
    dsimp [g, W96DigitEmbedding.phi, r]
    omega
  have tail_mem (n : ℕ) :
      g n ∈ W96DigitEmbedding.phi m K r '' (Set.range a ∩ Set.Ici N) := by
    refine ⟨a (N+n), ⟨⟨_, rfl⟩, ?_⟩, rfl⟩
    have index_le (j : ℕ) : j ≤ a j := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => exact (Nat.succ_le_succ ih).trans (ha (Nat.lt_succ_self j))
    exact le_trans (Nat.le_add_right N n) (index_le _)
  have subset : Set.range b ⊆ Set.range p ∪
      W96DigitEmbedding.phi m K r '' (Set.range a ∩ Set.Ici N) := by
    rintro _ ⟨n, rfl⟩
    by_cases h : n < l
    · exact Or.inl ⟨⟨n,h⟩, by simp [b, appendTail, h]⟩
    · exact Or.inr (by simpa only [b, appendTail, dif_neg h] using tail_mem (n-l))
  have hb : IsSidon (Set.range b) := by
    intro x hx y hy z hz w hw he
    exact hN x (subset hx) y (subset hy) z (subset hz) w (subset hw) he
  refine ⟨b, N, r, strict_append hp hg above, hb, ?_, ?_⟩
  · intro i
    simp [b, appendTail, i.isLt]
  · intro n
    have hge : ¬ l+n < l := by omega
    have hKM : K ≤ 4*m := by dsimp [K,m]; omega
    have hr := W96DigitEmbedding.real_upper (x := a (N+n)) (r := r) (d := 4)
      (show 0 < m by omega) (show m ≤ K by dsimp [K]; omega)
      (by exact_mod_cast hKM)
    have hnat : W96DigitEmbedding.phi m K r (a (N+n)) ≤ 4*a (N+n)+r := by
      exact_mod_cast hr
    simpa only [b, appendTail, dif_neg hge, Nat.add_sub_cancel_left, g] using hnat

/-- The registered root holds exactly when no sequence starting with this
finite prefix satisfies one fixed coefficient at all dyadic ranks. -/
theorem root_iff_prescribed_prefix {l : ℕ} (p : Fin l → ℕ)
    (hp : StrictMono p) (hs : IsSidon (Set.range p)) :
    (type_of% @Erdos1191.erdos_1191.parts.i) ↔
      ¬ ∃ b : ℕ → ℕ, StrictMono b ∧ IsSidon (Set.range b) ∧
        (∀ i : Fin l, b i.val = p i) ∧
        ∃ D : ℕ, ∀ k : ℕ, b (2^k) ≤ D*(k+1)*(2^k)^2 := by
  rw [W69UniformCap.root_iff_no_uniform_cap]
  constructor
  · rintro none ⟨b, hb, hS, _, cap⟩
    exact none ⟨b, hb, hS, cap⟩
  · rintro none ⟨a, ha, hA, D, cap⟩
    obtain ⟨b, q, C, hb, hB, prefix, tail⟩ := embed_after_prefix p hp hs ha hA
    exact none ⟨b, hb, hB, prefix,
      W96RankPrefix.transfer_dyadic_caps ha.monotone hb.monotone cap tail⟩

end W96PrescribedPrefix
