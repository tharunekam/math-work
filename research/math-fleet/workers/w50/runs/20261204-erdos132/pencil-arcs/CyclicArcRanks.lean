import CyclicGapBlocks

namespace Erdos132.CyclicArcRanks
open Finset
open scoped Classical
open Erdos132.CyclicGapBlocks (forward uniform_intersecting)

def heavy (phase : ℤ→ℝ) (period : ℝ) (k i : ℤ) : Prop :=
  period<2*(phase (i+k)-phase i)

/-- The lift of a sorted circular angle has a fixed period. Two disjoint
intervals of k successive gaps cannot both subtend more than half a turn. -/
private theorem overlap {n k : ℤ} {phase : ℤ→ℝ} {period : ℝ}
    (mono : Monotone phase) (shift : ∀i,phase (i+n)=phase i+period)
    (kpos : 0<k) {i j : ℤ} (i₀ : 0≤i) (inN : i<n)
    (j₀ : 0≤j) (jnN : j<n) (hi : heavy phase period k i) (hj : heavy phase period k j) :
    ∃x : ℤ,0≤x ∧ x<n ∧ forward n i x<k ∧ forward n j x<k := by
  have ordered {a b : ℤ} (a₀ : 0≤a) (anN : a<n) (b₀ : 0≤b) (bnN : b<n) (ab : a≤b)
      (ha : heavy phase period k a) (hb : heavy phase period k b) :
      ∃x : ℤ,0≤x ∧ x<n ∧ forward n a x<k ∧ forward n b x<k := by
    by_cases meet : b<a+k
    · exact ⟨b,b₀,bnN,by simp [forward,ab]; omega,by simpa [forward] using kpos⟩
    have wrap : a+n<b+k := by
      by_contra! sep
      have first := mono (show a+k≤b by omega)
      have last := mono sep
      rw [shift] at last
      dsimp [heavy] at ha hb
      linarith
    have distinct : ¬b≤a := by omega
    exact ⟨a,a₀,anN,by simpa [forward] using kpos,by simp [forward,distinct]; omega⟩
  by_cases ord : i≤j
  · exact ordered i₀ inN j₀ jnN ord hi hj
  · obtain ⟨x,x₀,xn,hj',hi'⟩ := ordered j₀ jnN i₀ inN (le_of_not_ge ord) hj hi
    exact ⟨x,x₀,xn,hi',hj'⟩

/-- No angular base site need be marked in the original indexing. -/
theorem heavy_start_card {n k : ℤ} {phase : ℤ→ℝ} {period : ℝ}
    (mono : Monotone phase) (shift : ∀i,phase (i+n)=phase i+period)
    (kpos : 0<k) (large : 2*k≤n) :
    ((Finset.Ico 0 n).filter (heavy phase period k)).card≤k.toNat := by
  classical
  let S := (Finset.Ico 0 n).filter (heavy phase period k)
  by_cases existsS : S.Nonempty
  · obtain ⟨b,hb⟩ := existsS
    have valid {i : ℤ} (hi : i∈S) : 0≤i ∧ i<n := mem_Ico.mp (mem_filter.mp hi).1
    obtain ⟨b₀,bnN⟩ := valid hb
    let idx (i : ℤ) := if i<b then i+n-b else i-b
    let T := S.image idx
    let ph (x : ℤ) := phase (x+b)
    have increasing : Monotone ph := fun _ _ e=>mono (add_le_add_right e b)
    have periodic (i : ℤ) : ph (i+n)=ph i+period := by
      change phase (i+n+b)=phase (i+b)+period
      rw [show i+n+b=i+b+n by omega,shift]
    have bounds (j : ℤ) (hj : j∈T) : 0≤j ∧ j<n := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨i₀,inN⟩ := valid hi
      dsimp [idx]
      split <;> omega
    have base : 0∈T := mem_image.mpr ⟨b,hb,by simp [idx]⟩
    have isHeavy (j : ℤ) (hj : j∈T) : heavy ph period k j := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      have deep := (mem_filter.mp hi).2
      change heavy phase period k i at deep
      dsimp [heavy] at deep
      dsimp [heavy,ph,idx]
      by_cases low : i<b
      · simp only [if_pos low]
        rw [show i+n-b+k+b=i+k+n by omega,show i+n-b+b=i+n by omega,shift,shift]
        linarith
      · simp only [if_neg low]
        simpa only [show i-b+k+b=i+k by omega,show i-b+b=i by omega] using deep
    have compatible (i : ℤ) (hi : i∈T) (j : ℤ) (hj : j∈T) :=
      overlap increasing periodic kpos (bounds i hi).1 (bounds i hi).2
        (bounds j hj).1 (bounds j hj).2 (isHeavy i hi) (isHeavy j hj)
    have grade := uniform_intersecting n k T kpos large bounds base compatible
    have injective : Set.InjOn idx (↑S : Set ℤ) := by
      intro i hi j hj h
      obtain ⟨i₀,inN⟩ := valid hi
      obtain ⟨j₀,jnN⟩ := valid hj
      dsimp [idx] at h
      split at h <;> split at h <;> omega
    change (S.image idx).card≤k.toNat at grade
    rwa [card_image_of_injOn injective] at grade
  · change S.card≤k.toNat
    rw [not_nonempty_iff_eq_empty.mp existsS]
    simp

/-- With a sorted cyclic lift, a closed short arc starting or ending at i
and containing n-k+1 consecutive sites leaves a heavy k-gap block with i
as an endpoint. Count all eligible sites, without selecting just one arc. -/
theorem short_arc_card {n k : ℤ} {phase : ℤ→ℝ} {period : ℝ}
    (mono : Monotone phase) (shift : ∀i,phase (i+n)=phase i+period)
    (kpos : 0<k) (large : 2*k≤n) (Y : Finset ℤ) (valid : Y⊆Finset.Ico 0 n)
    (arc : ∀i∈Y,2*(phase (i+n-k)-phase i)<period ∨
                 2*(phase i-phase (i-(n-k)))<period) : Y.card≤2*k.toNat := by
  classical
  let S := (Finset.Ico 0 n).filter (heavy phase period k)
  let next (j : ℤ) := if n≤j+k then j+k-n else j+k
  have cover : Y⊆S∪S.image next := by
    intro i hi
    obtain ⟨i₀,inN⟩ := mem_Ico.mp (valid hi)
    rcases arc i hi with rightArc|leftArc
    · apply mem_union_right
      let j := if i<k then i+n-k else i-k
      have jbounds : j∈Finset.Ico 0 n := by
        apply mem_Ico.mpr
        dsimp [j]
        split <;> omega
      have jheavy : heavy phase period k j := by
        dsimp [heavy,j]
        by_cases low : i<k
        · simp only [if_pos low]
          rw [show i+n-k+k=i+n by omega,shift]
          linarith
        · simp only [if_neg low]
          rw [sub_add_cancel]
          rw [show i+n-k=i-k+n by omega,shift] at rightArc
          linarith
      have back : next j=i := by
        dsimp [next,j]
        by_cases low : i<k <;> simp only [low,if_true,if_false] <;> split <;> omega
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨jbounds,jheavy⟩,back⟩
    · apply mem_union_left
      refine mem_filter.mpr ⟨valid hi,?_⟩
      dsimp [heavy]
      have h := shift (i-(n-k))
      rw [show i-(n-k)+n=i+k by omega] at h
      linarith
  have main := (card_le_card cover).trans (card_union_le S (S.image next))
  have h₁ : S.card≤k.toNat := heavy_start_card mono shift kpos large
  have h₂ : (S.image next).card≤S.card := card_image_le
  omega

end Erdos132.CyclicArcRanks
#print axioms Erdos132.CyclicArcRanks.heavy_start_card
#print axioms Erdos132.CyclicArcRanks.short_arc_card
