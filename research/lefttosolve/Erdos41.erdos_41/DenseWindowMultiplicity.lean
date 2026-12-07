module
prelude
public import UnfoldedGapBanach
public import GapTranslateFibres
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace Erdos41.DenseWindowMultiplicity
open scoped BigOperators

/-- A disjoint family of short blocks of a single B₃ parent spends every
strictly increasing pair on a different positive native gap. One further
short anchor block bounds the total gap budget. All block positions are free. -/
theorem sum (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    {ι : Type*} (C : Finset ι) (q : ι → Finset Nat) (l : ι → Nat) (h : Nat)
    (sites : ∀ i∈C,∀ x∈q i,x∈A ∧ l i≤x ∧ x≤l i+h)
    (separate : ∀ i∈C,∀ j∈C,∀ x∈q i,x∈q j → i=j)
    (T : Finset Nat) (L k : Nat)
    (anchors : ∀ x∈T,x∈A ∧ L≤x ∧ x≤L+k) :
    (T.card-1)*(∑ i ∈ C,(q i).card.choose 2)≤2*(k+h+1) := by
  classical
  let pairs (i : ι) := ((q i) ×ˢ (q i)).filter (fun p => p.1<p.2)
  let D := C.sigma pairs
  let gap (p : (i : ι) × (Nat × Nat)) := p.2.2-p.2.1
  let G := D.image gap
  have read {i : ι} {a b : Nat} (mem : Sigma.mk i (a,b)∈D) :
      i∈C ∧ a∈q i ∧ b∈q i ∧ a<b := by
    obtain ⟨hi,hp⟩ := Finset.mem_sigma.mp mem
    obtain ⟨hab,lt⟩ := Finset.mem_filter.mp hp
    exact ⟨hi,(Finset.mem_product.mp hab).1,(Finset.mem_product.mp hab).2,lt⟩
  have distinct : Set.InjOn gap (D : Set _) := by
    rintro ⟨i,a,b⟩ h₁ ⟨j,u,v⟩ h₂ eq
    obtain ⟨hi,ha,hb,ab⟩ := read h₁
    obtain ⟨hj,hu,hv,uv⟩ := read h₂
    change b-a=v-u at eq
    have right : u+(b-a)=v := by omega
    have left : a+(b-a)=b := by omega
    have au := (GapTranslateFibres.hits (UnfoldedMixedShellCharge.unique A B)
      (sites i hi a ha).1 (sites j hj u hu).1
      (show u+(b-a)∈A from right.symm ▸ (sites j hj v hv).1) (by omega : 0<b-a)).mp
      (show a+(b-a)∈A from left.symm ▸ (sites i hi b hb).1)
    have carried : a∈q j := au.symm ▸ hu
    have ij := separate i hi j hj a ha carried
    have bv : b=v := by omega
    subst j
    subst u
    subst v
    rfl
  have witness (d : Nat) (hd : d∈G) : ∃ z,0<d ∧ d≤h ∧ z∈A ∧ z+d∈A := by
    obtain ⟨⟨i,a,b⟩,mem,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hi,ha,hb,ab⟩ := read mem
    obtain ⟨aa,al,_⟩ := sites i hi a ha
    obtain ⟨ba,_,br⟩ := sites i hi b hb
    change ∃ z,0<b-a ∧ b-a≤h ∧ z∈A ∧ z+(b-a)∈A
    refine ⟨a,by omega,by omega,aa,?_⟩
    rwa [show a+(b-a)=b by omega]
  let z (d : Nat) := if hd : d∈G then (witness d hd).choose else 0
  have cap := UnfoldedGapBanach.packing A B T G L k 0 h z anchors (by
    intro d hd
    have props := (witness d hd).choose_spec
    exact ⟨props.1,Nat.zero_le _,by simpa only [Nat.zero_add] using props.2.1,by
      simpa only [z,dif_pos hd] using props.2.2⟩)
  have size : G.card=∑ i ∈ C,(q i).card.choose 2 := by
    calc
      G.card = D.card := Finset.card_image_of_injOn distinct
      _ = ∑ i ∈ C,(pairs i).card := Finset.card_sigma _ _
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.card_product_filter_lt)
  simpa only [size] using cap

/-- m sites per diameter-h block imply the uniform bound needed for the
single-scale packing number in the dense-centre radius game. -/
theorem blocks (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    {ι : Type*} (C : Finset ι) (q : ι → Finset Nat) (l : ι → Nat) (h m : Nat)
    (sites : ∀ i∈C,∀ x∈q i,x∈A ∧ l i≤x ∧ x≤l i+h)
    (separate : ∀ i∈C,∀ j∈C,∀ x∈q i,x∈q j → i=j)
    (rich : ∀ i∈C,m≤(q i).card) :
    (m-1)*(C.card*m.choose 2)≤2*(h+h+1) := by
  rcases C.eq_empty_or_nonempty with empty|nonempty
  · simp [empty]
  obtain ⟨i,hi⟩ := nonempty
  have lower : C.card*m.choose 2≤∑ j ∈ C,(q j).card.choose 2 := calc
    _ = ∑ _j ∈ C,m.choose 2 := by rw [Finset.sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun j hj => Nat.choose_le_choose 2 (rich j hj))
  exact (Nat.mul_le_mul (Nat.sub_le_sub_right (rich i hi) 1) lower).trans
    (sum A B C q l h sites separate (q i) (l i) h (sites i hi))

end Erdos41.DenseWindowMultiplicity
#print axioms Erdos41.DenseWindowMultiplicity.sum
#print axioms Erdos41.DenseWindowMultiplicity.blocks
