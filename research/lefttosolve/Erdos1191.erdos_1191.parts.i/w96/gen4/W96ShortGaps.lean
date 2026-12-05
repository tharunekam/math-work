import W96UniformPrefix
import W96SidonUnion

/-! Only old gaps strictly smaller than the digit width can force a deletion. -/

namespace W96ShortGaps

open Set W96DigitEmbedding W96FiniteDeletion W96UniformPrefix

/-- Old positive gaps small enough to occur inside a single digit block. -/
def shortGaps (F : Finset ℕ) (m : ℕ) : Finset ℕ := (positiveGaps F).filter (· < m)

theorem card_shortGaps_le (F : Finset ℕ) (m : ℕ) :
    (shortGaps F m).card ≤ min (m-1) (F.card.choose 2) := by
  have sub : shortGaps F m ⊆ Finset.Ico 1 m := by
    intro d hd
    obtain ⟨hg,hm⟩ := Finset.mem_filter.mp hd
    obtain ⟨a,_,b,_,hab,eqn⟩ := mem_positiveGaps.mp hg
    exact Finset.mem_Ico.mpr ⟨by omega,hm⟩
  apply le_min
  · simpa only [Nat.card_Ico] using Finset.card_le_card sub
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_positiveGaps_le F)

/-- In blocks of period K and width m, a gap shorter than the separation
between consecutive blocks must be strictly smaller than m. -/
theorem gap_lt_width {B K r m x y : ℕ} (space : B+m ≤ K)
    (hx : r ≤ x%K ∧ x%K < r+m) (hy : r ≤ y%K ∧ y%K < r+m)
    (hxy : x < y) (small : y-x ≤ B) : y-x < m := by
  have xdec := Nat.mod_add_div x K
  have ydec := Nat.mod_add_div y K
  have order := Nat.div_le_div_right (c := K) hxy.le
  by_cases eqn : x/K = y/K
  · rw [eqn] at xdec
    omega
  · have lt : x/K < y/K := by omega
    have jump := Nat.mul_le_mul_left K (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at jump
    omega

private abbrev band (B m x : ℕ) :=
  m+2*B ≤ x%(3*m+6*B) ∧ x%(3*m+6*B) < m+2*B+m

private theorem mixed_ne {B m f x y z : ℕ} (_hm : 0 < m) (hf : f ≤ B)
    (hx : band B m x) (hy : band B m y) (hz : band B m z) : f+x ≠ y+z := by
  intro he
  let K := 3*m+6*B
  change m+2*B ≤ x%K ∧ x%K < m+2*B+m at hx
  change m+2*B ≤ y%K ∧ y%K < m+2*B+m at hy
  change m+2*B ≤ z%K ∧ z%K < m+2*B+m at hz
  have hK : K = 3*m+6*B := rfl
  have hfmod : f%K = f := Nat.mod_eq_of_lt (by omega)
  have hmix : (f+x)%K = f+x%K := by
    rw [Nat.add_mod,hfmod,Nat.mod_eq_of_lt (show f+x%K < K by omega)]
  have hmod := congrArg (fun u : ℕ => u%K) he
  change (f+x)%K = (y+z)%K at hmod
  rw [hmix,Nat.add_mod] at hmod
  by_cases h : y%K+z%K < K
  · rw [Nat.mod_eq_of_lt h] at hmod
    omega
  · have hge : K ≤ y%K+z%K := by omega
    have hlt : y%K+z%K-K < K := by omega
    rw [Nat.mod_eq_sub_mod hge,Nat.mod_eq_of_lt hlt] at hmod
    omega

/-- Every positive width is admissible. The same finite removal realizes
the exact old prefix and both counting inequalities at all image cutoffs. -/
theorem exists_short_extension (F : Finset ℕ) {S : Set ℕ} {B m : ℕ}
    (hF : IsSidon (F : Set ℕ)) (hS : IsSidon S) (old : ∀ a ∈ F, a ≤ B) (hm : 0 < m) :
    let f := phi m (3*m+6*B) (m+2*B)
    ∃ R : Finset ℕ, (R : Set ℕ) ⊆ f '' S ∧ R.card ≤ (shortGaps F m).card ∧
      let G := (F : Set ℕ) ∪ ((f '' S) \ (R : Set ℕ))
      IsSidon G ∧ G ∩ Iio (f 0) = (F : Set ℕ) ∧
      ∀ x, (through S x).card + F.card ≤ (through G (f x)).card + R.card ∧
        (through G (f x)).card ≤ (through S x).card + F.card := by
  let f := phi m (3*m+6*B) (m+2*B)
  have hincr : StrictMono f := strictMono_phi (by omega)
  have hImage : IsSidon (f '' S) := sidon_image hm (by omega) hS
  obtain ⟨R,sub,size,hits⟩ := upper_endpoints hImage (shortGaps F m)
  let T := (f '' S) \ (R : Set ℕ)
  have hT : IsSidon T := fun a ha b hb c hc d hd => hImage a ha.1 b hb.1 c hc.1 d hd.1
  have digit (x : ℕ) (hx : x ∈ T) : band B m x := by
    obtain ⟨⟨u,_,rfl⟩,_⟩ := hx
    dsimp only [band,f]
    rw [phi_mod hm (show m+2*B+m ≤ 3*m+6*B by omega)]
    have low := Nat.mod_lt u hm
    omega
  have high (x : ℕ) (hx : x ∈ T) : 2*B < x := by
    have hlo := (digit x hx).1
    have hle := Nat.mod_le x (3*m+6*B)
    omega
  have before (a : ℕ) (ha : a ∈ F) : a < f 0 := by
    have h := old a ha
    simp only [f,phi,Nat.zero_div,mul_zero,zero_add,Nat.zero_mod,add_zero]
    omega
  have dis (a : ℕ) (ha : a ∈ F) (ht : a ∈ T) : False := by
    have h := old a ha
    have h' := high a ht
    omega
  have mixedOld (a : ℕ) (_ha : a ∈ F) (x : ℕ) (hx : x ∈ T)
      (b : ℕ) (hb : b ∈ F) (c : ℕ) (hc : c ∈ F) : a+x ≠ b+c := by
    have highX := high x hx
    have highB := old b hb
    have highC := old c hc
    omega
  have mixedNew (a : ℕ) (ha : a ∈ F) (x : ℕ) (hx : x ∈ T)
      (y : ℕ) (hy : y ∈ T) (z : ℕ) (hz : z ∈ T) : a+x ≠ y+z :=
    mixed_ne hm (old a ha) (digit x hx) (digit y hy) (digit z hz)
  refine ⟨R,sub,size,?_,?_,count_after_embedding hincr before⟩
  · apply (W96SidonUnion.sidon_union_iff hF hT dis mixedOld mixedNew).mpr
    constructor
    · intro a ha b hb x hx y hy hab hxy he
      have hB := old b hb
      have inside := gap_lt_width (B := B) (by omega : B+m ≤ 3*m+6*B)
        (digit x hx) (digit y hy) hxy (by omega)
      exact hy.2 (hits x hx.1 y hy.1 hxy (Finset.mem_filter.mpr
        ⟨mem_positiveGaps.mpr ⟨a,ha,b,hb,hab,he⟩,inside⟩))
    · intro a ha b hb x hx y hy
      have ha' := old a ha
      have hb' := old b hb
      have hx' := high x hx
      omega
  · ext z
    constructor
    · rintro ⟨hz | ⟨⟨y,_,rfl⟩,_⟩,hlt⟩
      · exact hz
      · exact ((not_lt_of_ge (hincr.monotone (Nat.zero_le y))) hlt).elim
    · intro hz
      exact ⟨Or.inl hz,before z hz⟩

/-- Width one deletes no marks, giving a direct affine extension. -/
theorem affine_extension (F : Finset ℕ) {S : Set ℕ} {B : ℕ}
    (hF : IsSidon (F : Set ℕ)) (hS : IsSidon S) (old : ∀ a ∈ F, a ≤ B) :
    IsSidon ((F : Set ℕ) ∪ (fun x => (3+6*B)*x+(1+2*B)) '' S) := by
  obtain ⟨R,_,size,hs,_,_⟩ := exists_short_extension F (m := 1) hF hS old (by decide)
  have hbound := (card_shortGaps_le F 1).trans (min_le_left _ _)
  have hz : R.card = 0 := by omega
  have he : R = ∅ := Finset.card_eq_zero.mp hz
  subst R
  have affine : phi 1 (3 + 6*B) (1 + 2*B) = (fun x => (3+6*B)*x+(1+2*B)) := by
    funext x
    simp [phi]
    omega
  simpa [affine] using hs

end W96ShortGaps
