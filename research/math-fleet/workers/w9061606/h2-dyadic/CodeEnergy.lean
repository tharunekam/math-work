module
public import W96WeightInput
public import EndpointScale

@[expose] public section
namespace Erdos1191.CodeEnergy
open Finset EndpointTriangle EndpointScale
open W96RegularEndpoint.W96PeakEndpointCounts
open W96RegularEndpoint.W96PeakEndpointUpper

private theorem read {b : ℕ → ℕ} (h : Consistent b) {x y : ℕ}
    (hx : Mark b x) (hy : Mark b y) (xy : x<y) : b (y-x)=x := by
  obtain ⟨i,hi,bi,xi⟩ := hx
  obtain ⟨j,hj,bj,yj⟩ := hy
  exact h i j x y hi hj bi bj xi yj xy

/-- Transport W96's uniform finite Sidon weight estimate to the exact natural
endpoint weights of H2. Translation preserves every nonzero difference. -/
theorem mark_energy (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    (∑ x ∈ markPrefix b (4^k), Nat.sqrt (4^k/x))^2 ≤ 1042*(k+1)*4^k := by
  classical
  let N := (4:ℕ)^k
  let E := markPrefix b N
  let S := E.image (fun x => x-1)
  have liftMark (x) (hx : x∈S) : Mark b (x+1) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨pos,_⟩,mark⟩ := in_prefix.mp hz
    rwa [Nat.sub_add_cancel pos]
  have gap (x y z t : ℕ) (hx : x∈S) (hy : y∈S) (hz : z∈S) (ht : t∈S)
      (xy : x<y) (zt : z<t) (g : y-x=t-z) : x=z ∧ y=t := by
    have left := read h (liftMark x hx) (liftMark y hy) (show x+1<y+1 by omega)
    have right := read h (liftMark z hz) (liftMark t ht) (show z+1<t+1 by omega)
    simp only [Nat.add_sub_add_right] at left right
    rw [g,right] at left
    omega
  have sid : IsSidon (S : Set ℕ) := by
    intro a ha v hv c hc d hd eq
    rcases lt_trichotomy a v with av|av|va
    · have dc : d<c := by omega
      have pair := gap a v d c ha hv hd hc av dc (by omega)
      exact Or.inr ⟨pair.1,pair.2.symm⟩
    · exact Or.inl ⟨av,by omega⟩
    · have cd : c<d := by omega
      have pair := gap v a c d hv ha hc hd va cd (by omega)
      exact Or.inr ⟨pair.2,pair.1.symm⟩
  have full : S.filter (·≤4^k) = S := by
    ext y
    apply mem_filter.trans
    constructor
    · exact And.left
    · intro hy
      obtain ⟨z,hz,eq⟩ := mem_image.mp hy
      have bound := (in_prefix.mp hz).1.2
      exact ⟨hy,by change z≤4^k at bound; omega⟩
  have w := mark_weight_square sid k
  rw [full] at w
  have sum_eq : (∑ x ∈ S, weight N x) = ∑ x ∈ E, Nat.sqrt (N/x) := by
    unfold S
    rw [sum_image]
    · apply sum_congr rfl
      intro x hx
      simp only [weight,Nat.sub_add_cancel (in_prefix.mp hx).1.1]
    · intro x hx y hy eq
      have xl := (in_prefix.mp hx).1.1
      have yl := (in_prefix.mp hy).1.1
      change x-1=y-1 at eq
      omega
  change (∑ x ∈ S, weight N x)^2 ≤ _ at w
  rwa [sum_eq] at w

/-- Every consistent code lies below W96's square-root cumulative ceiling.
The numerator representation avoids all rounding at geometric scales. -/
theorem aggregate_energy (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    (aggregate b k)^2 ≤ 4168*(k+1)*4^k := by
  classical
  let E := markPrefix b (4^k)
  let W := ∑ x ∈ E, Nat.sqrt (4^k/x)
  have d := DyadicMass.mass_bounds E k (fun x hx => (in_prefix.mp hx).1.1)
  have eq (t : ℕ) : E.filter (fun x => x≤4^(k-t))=markPrefix b (4^(k-t)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hi,small⟩ := mem_filter.mp hx
      obtain ⟨⟨pos,_⟩,xm⟩ := in_prefix.mp hi
      exact in_prefix.mpr ⟨⟨pos,small⟩,xm⟩
    · intro hx
      obtain ⟨⟨pos,small⟩,xm⟩ := in_prefix.mp hx
      have hi : 4^(k-t) ≤ (4:ℕ)^k := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      exact mem_filter.mpr ⟨in_prefix.mpr ⟨⟨pos,small.trans hi⟩,xm⟩,small⟩
  simp only [eq] at d
  change W≤aggregate b k ∧ aggregate b k≤2*W at d
  have sq := Nat.pow_le_pow_left d.2 2
  have w : W^2≤1042*(k+1)*4^k := mark_energy b h k
  nlinarith only [w,sq]

/-- An unconditional restriction on the actual code, valid also when its
value is arbitrarily large along other subsequences. -/
theorem value_energy (b : ℕ → ℕ) (h : Consistent b) (k : ℕ) :
    (value b (4^k))^2 ≤ 1042*(k+1)*4^k*(count b (k+1))^2 := by
  let W := ∑ x ∈ markPrefix b (4^k), Nat.sqrt (4^k/x)
  have box := (sandwich b h (4^k)).2
  have cards : (markPrefix b (2*4^k)).card ≤ count b (k+1) := by
    apply card_le_card
    intro x hx
    obtain ⟨⟨pos,small⟩,xm⟩ := in_prefix.mp hx
    exact in_prefix.mpr ⟨⟨pos,by rw [pow_succ]; omega⟩,xm⟩
  have upper : value b (4^k) ≤ W*count b (k+1) :=
    box.trans (by rw [Nat.mul_comm W]; exact Nat.mul_le_mul_right W cards)
  have square := Nat.pow_le_pow_left upper 2
  rw [mul_pow] at square
  exact square.trans (Nat.mul_le_mul_right _ (mark_energy b h k))

/-- A positive lower H2 mean forces a critical lower counting profile at every
next scale, independently of all upper estimates on that mean. -/
theorem count_lower (b : ℕ → ℕ) (h : Consistent b) (k m : ℕ) (lo : 4^k≤m*value b (4^k)) :
    4^k ≤ 1042*m^2*(k+1)*(count b (k+1))^2 := by
  have sq := Nat.pow_le_pow_left lo 2
  rw [mul_pow] at sq
  have bound := sq.trans (Nat.mul_le_mul_left _ (value_energy b h k))
  have raw : 4^k*4^k ≤ 4^k*(1042*m^2*(k+1)*(count b (k+1))^2) := by
    calc
      _ = ((4:ℕ)^k)^2 := by ring
      _ ≤ _ := bound
      _ = _ := by ring
  by_contra! bad
  exact (Nat.not_lt_of_ge raw) (Nat.mul_lt_mul_of_pos_left bad (Nat.pow_pos (by decide)))

/-- A zero-start discounted history cannot carry more than four times the
quadratic charge on its increments. This handles annuli with an arbitrary
starting scale and needs no regularity assumption on the counts. -/
theorem history_energy (profile increment : ℕ → ℚ) (zero : profile 0=0)
    (step : ∀ i, 2*profile (i+1)=profile i+2*increment (i+1)) (k : ℕ) :
    (∑ i ∈ range (k+1), (profile i)^2) + (profile k)^2 ≤
      4*∑ i ∈ range (k+1), (increment i)^2 := by
  induction k with
  | zero => simp [zero,sq_nonneg]
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ (f:=fun i => (increment i)^2)]
    have recurrence := step k
    have eq : 4*(profile (k+1))^2=(profile k+2*increment (k+1))^2 := by
      calc _ = (2*profile (k+1))^2 := by ring
           _ = _ := by rw [recurrence]
    nlinarith only [ih,eq,sq_nonneg (profile k-2*increment (k+1))]

end Erdos1191.CodeEnergy
#print axioms Erdos1191.CodeEnergy.mark_energy
#print axioms Erdos1191.CodeEnergy.value_energy
#print axioms Erdos1191.CodeEnergy.count_lower
#print axioms Erdos1191.CodeEnergy.history_energy

#print axioms Erdos1191.CodeEnergy.aggregate_energy
