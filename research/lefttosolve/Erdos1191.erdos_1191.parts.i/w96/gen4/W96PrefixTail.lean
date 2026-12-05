import W96SidonExtension
import W96DigitEmbedding

/-! Removing short gaps and adjoining a residue band to a Sidon prefix. -/

namespace W96PrefixTail

/-- Beyond a finite cutoff all positive gaps of a natural Sidon set exceed any prescribed bound. -/
theorem exists_tail_gap {S : Set ℕ} (hS : IsSidon S) (B : ℕ) :
    ∃ N, ∀ x ∈ S, ∀ y ∈ S, N ≤ x → x < y → B < y - x := by
  induction B with
  | zero =>
    exact ⟨0, fun x _ y _ _ hxy => by omega⟩
  | succ B ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hex : ∃ u ∈ S, ∃ v ∈ S, u < v ∧ v - u = B + 1
    · obtain ⟨u, hu, v, hv, huv, hdiff⟩ := hex
      refine ⟨max N (u + 1), ?_⟩
      intro x hx y hy hn hxy
      have hcut := (le_max_left N (u+1)).trans hn
      have hleft := (le_max_right N (u+1)).trans hn
      have hsmall := hN x hx y hy hcut hxy
      by_contra! hbad
      have hsum : y + u = v + x := by omega
      rcases hS y hy v hv u hu x hx hsum with h | h <;> omega
    · refine ⟨N, ?_⟩
      intro x hx y hy hn hxy
      have hsmall := hN x hx y hy hn hxy
      by_contra! hbad
      exact hex ⟨x, hx, y, hy, hxy, by omega⟩

/-- A mixed prefix–tail sum cannot match a tail–tail sum in the prescribed modular band. -/
theorem mixed_ne_two_tail {B m f x y z : ℕ} (hm : 2 * B + 2 < m) (hf : f ≤ B)
    (hx : m + 2 * B ≤ x % (3*m+6*B) ∧ x % (3*m+6*B) < 2*m+2*B)
    (hy : m + 2 * B ≤ y % (3*m+6*B) ∧ y % (3*m+6*B) < 2*m+2*B)
    (hz : m + 2 * B ≤ z % (3*m+6*B) ∧ z % (3*m+6*B) < 2*m+2*B) :
    f + x ≠ y + z := by
  intro he
  let K := 3*m+6*B
  change m + 2*B ≤ x % K ∧ x % K < 2*m+2*B at hx
  change m + 2*B ≤ y % K ∧ y % K < 2*m+2*B at hy
  change m + 2*B ≤ z % K ∧ z % K < 2*m+2*B at hz
  have hK : K = 3*m+6*B := rfl
  have hfmod : f % K = f := Nat.mod_eq_of_lt (by omega)
  have hmix : (f+x) % K = f + x % K := by
    rw [Nat.add_mod, hfmod, Nat.mod_eq_of_lt (show f + x % K < K by omega)]
  have hmod := congrArg (fun n : ℕ => n % K) he
  change (f+x) % K = (y+z) % K at hmod
  rw [hmix, Nat.add_mod] at hmod
  by_cases h : y % K + z % K < K
  · rw [Nat.mod_eq_of_lt h] at hmod
    omega
  · have hge : K ≤ y % K + z % K := by omega
    have hlt : y % K + z % K - K < K := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt] at hmod
    omega

/-- Disjoint positive differences suffice to attach a Sidon tail in the digit band. -/
theorem sidon_union_of_separated_gaps {F T : Set ℕ} {B m : ℕ}
    (hF : IsSidon F) (hT : IsSidon T) (hOld : ∀ x ∈ F, x ≤ B)
    (hm : 2 * B + 2 < m)
    (hBand : ∀ x ∈ T, m + 2*B ≤ x % (3*m+6*B) ∧ x % (3*m+6*B) < 2*m+2*B)
    (sep : ∀ a ∈ F, ∀ b ∈ F, ∀ x ∈ T, ∀ y ∈ T, a < b → x < y → b-a ≠ y-x) :
    IsSidon (F ∪ T) := by
  have bad {f x y z : ℕ} (hf : f ∈ F) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) :
      f + x ≠ y + z :=
    mixed_ne_two_tail hm (hOld f hf) (hBand x hx) (hBand y hy) (hBand z hz)
  have classify (x : ℕ) (hx : x ∈ F ∪ T) :
      (x ∈ F ∧ x ≤ B) ∨ (x ∈ T ∧ 2*B < x) := by
    rcases hx with h | h
    · exact Or.inl ⟨h, hOld x h⟩
    · have hlo := (hBand x h).1
      have hle := Nat.mod_le x (3*m+6*B)
      exact Or.inr ⟨h, by omega⟩
  intro a ha b hb c hc d hd he
  rcases classify a ha with ⟨haF, haB⟩ | ⟨haT, haB⟩ <;>
    rcases classify b hb with ⟨hbF, hbB⟩ | ⟨hbT, hbB⟩ <;>
    rcases classify c hc with ⟨hcF, hcB⟩ | ⟨hcT, hcB⟩ <;>
    rcases classify d hd with ⟨hdF, hdB⟩ | ⟨hdT, hdB⟩
  all_goals first
    | exact hF a haF b hbF c hcF d hdF he
    | exact hT a haT b hbT c hcT d hdT he
    | exact Or.inl (W96SidonExtension.mixed_sum_inj sep haF hbF hcT hdT he)
    | exact Or.inr (W96SidonExtension.mixed_sum_inj sep haF hdF hcT hbT (by omega))
    | exact Or.inr (and_comm.mp (W96SidonExtension.mixed_sum_inj sep hcF hbF haT hdT (by omega)))
    | exact Or.inl (and_comm.mp (W96SidonExtension.mixed_sum_inj sep hcF hdF haT hbT (by omega)))
    | exact False.elim (bad haF hcT hbT hdT (by omega))
    | exact False.elim (bad hbF hdT haT hcT (by omega))
    | exact False.elim (bad hcF haT hbT hdT (by omega))
    | exact False.elim (bad hdF hbT haT hcT (by omega))
    | omega

/-- A Sidon tail in a digit band can be adjoined without changing the old marks. -/
theorem sidon_union_digit_band {F T : Set ℕ} {B m : ℕ}
    (hF : IsSidon F) (hT : IsSidon T) (hOld : ∀ x ∈ F, x ≤ B)
    (hm : 2 * B + 2 < m)
    (hBand : ∀ x ∈ T, m + 2*B ≤ x % (3*m+6*B) ∧ x % (3*m+6*B) < 2*m+2*B)
    (hGaps : ∀ x ∈ T, ∀ y ∈ T, x < y → B < y-x) :
    IsSidon (F ∪ T) := by
  apply sidon_union_of_separated_gaps hF hT hOld hm hBand
  intro a _ b hb x hx y hy _ hxy
  have hab := hOld b hb
  have hgap := hGaps x hx y hy hxy
  omega

/-- The digit-encoded tail of any natural Sidon set can follow the prescribed prefix. -/
theorem exists_sidon_encoded_tail {F S : Set ℕ} {B m : ℕ}
    (hF : IsSidon F) (hS : IsSidon S) (hOld : ∀ x ∈ F, x ≤ B)
    (hm : 2 * B + 2 < m) :
    ∃ N, IsSidon (F ∪ W96DigitEmbedding.phi m (3*m+6*B) (m+2*B) '' (S ∩ Set.Ici N)) := by
  obtain ⟨N, hN⟩ := exists_tail_gap hS B
  refine ⟨N, ?_⟩
  have hmpos : 0 < m := by omega
  have hK : m ≤ 3*m+6*B := by omega
  have htail : IsSidon (S ∩ Set.Ici N) := by
    intro a ha b hb c hc d hd he
    exact hS a ha.1 b hb.1 c hc.1 d hd.1 he
  apply sidon_union_digit_band hF (W96DigitEmbedding.sidon_image (K := 3*m+6*B) (r := m+2*B) hmpos (by omega) htail) hOld hm
  · rintro _ ⟨a, _, rfl⟩
    rw [W96DigitEmbedding.phi_mod (K := 3*m+6*B) (r := m+2*B) hmpos (by omega) a]
    have hrest := Nat.mod_lt a hmpos
    omega
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hxy
    have hab : a < b := by
      by_contra! hrev
      exact (not_lt_of_ge ((W96DigitEmbedding.strictMono_phi (r := m+2*B) hK).monotone hrev)) hxy
    exact lt_of_lt_of_le (hN a ha.1 b hb.1 ha.2 hab)
      (W96DigitEmbedding.gap_le hK hab.le)

end W96PrefixTail
