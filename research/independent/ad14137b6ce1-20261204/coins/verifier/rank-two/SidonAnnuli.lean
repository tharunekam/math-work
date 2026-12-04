import Mathlib

namespace IndependentCoins489584.RankTwo
open Finset

/-- Multiplicity bound for a fixed positive difference, on every finite subfamily. -/
def DiffTwo (S : Set ℕ) : Prop :=
  ∀ d : ℕ, 0<d → ∀ F : Finset ℕ, (∀ x∈F, x∈S ∧ x+d∈S) → F.card≤2

def forward (F : Finset ℕ) (L : ℕ) : Finset (ℕ×ℕ) :=
  (F×ˢF).filter (fun p => p.1<p.2 ∧ p.2≤p.1+L)

theorem mem_forward {F : Finset ℕ} {L : ℕ} {x y : ℕ} :
    (x,y) ∈ forward F L ↔ x∈F ∧ y∈F ∧ x<y ∧ y≤x+L := by
  simp only [forward,mem_filter,mem_product]
  tauto

theorem forward_card {S : Set ℕ} (d2 : DiffTwo S) {F : Finset ℕ}
    (sub : ∀ x∈F, x∈S) (L : ℕ) : (forward F L).card≤2*L := by
  let Δ (p : ℕ×ℕ) := p.2-p.1
  have maps (p : ℕ×ℕ) (hp : p∈forward F L) : Δ p∈Icc 1 L := by
    rcases p with ⟨x,y⟩
    obtain ⟨_,_,lt,le⟩ := mem_forward.mp hp
    simp only [mem_Icc,Δ]
    omega
  have fiber (d : ℕ) (hd : d∈Icc 1 L) :
      ((forward F L).filter (fun p => Δ p=d)).card≤2 := by
    let T := (forward F L).filter (fun p => Δ p=d)
    have info {x y : ℕ} (h : (x,y)∈T) : x∈S ∧ y∈S ∧ y=x+d := by
      obtain ⟨h1,h2⟩ := mem_filter.mp h
      obtain ⟨hx,hy,lt,_⟩ := mem_forward.mp h1
      change y-x=d at h2
      exact ⟨sub x hx,sub y hy,by omega⟩
    have inj : Set.InjOn Prod.fst (T : Set (ℕ×ℕ)) := by
      rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv eq
      change x=u at eq
      obtain ⟨_,_,h1⟩ := info hxy
      obtain ⟨_,_,h2⟩ := info huv
      exact Prod.ext eq (by omega)
    change T.card≤2
    rw [← card_image_of_injOn inj]
    apply d2 d (mem_Icc.mp hd).1
    intro x hx
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨huS,hvS,eqv⟩ := info hu
    exact ⟨huS,eqv ▸ hvS⟩
  simpa using card_le_mul_card_image_of_maps_to maps 2 fiber

/-- Short ordered pairs in either direction. -/
def nearby (F : Finset ℕ) (L : ℕ) : Finset (ℕ×ℕ) :=
  forward F L ∪ (forward F L).image Prod.swap

theorem nearby_card {S : Set ℕ} (d2 : DiffTwo S) {F : Finset ℕ}
    (sub : ∀ x∈F, x∈S) (L : ℕ) : (nearby F L).card≤4*L := by
  have bound := forward_card d2 sub L
  have h := card_union_le (forward F L) ((forward F L).image Prod.swap)
  have im := card_image_le (f := @Prod.swap ℕ ℕ) (s := forward F L)
  unfold nearby
  omega

theorem mem_nearby {F : Finset ℕ} {L x y : ℕ} (hx : x∈F) (hy : y∈F)
    (ne : x≠y) (h1 : x≤y+L) (h2 : y≤x+L) : (x,y)∈nearby F L := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact mem_union_left _ (mem_forward.mpr ⟨hx,hy,h,h2⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_forward.mpr ⟨hy,hx,h,h1⟩,rfl⟩)

theorem bounded_size_sq {S : Set ℕ} (d2 : DiffTwo S) {F : Finset ℕ} {X : ℕ}
    (sub : ∀ x∈F, x∈S) (upto : ∀ x∈F, x≤X) : F.card^2≤F.card+4*X := by
  have inc : F.offDiag ⊆ nearby F X := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp h
    apply mem_nearby hx hy ne <;> have := upto _ hx <;> have := upto _ hy <;> omega
  have h := (card_le_card inc).trans (nearby_card d2 sub X)
  rw [offDiag_card] at h
  rw [sq]
  omega

/-- Number of elements in a square initial interval has an explicit square-root bound. -/
theorem bounded_size {S : Set ℕ} (d2 : DiffTwo S) {F : Finset ℕ} {a : ℕ}
    (sub : ∀ x∈F, x∈S) (upto : ∀ x∈F, x≤a^2) (ha : 1≤a) : F.card≤3*a := by
  have H := bounded_size_sq d2 sub upto
  by_contra! bad
  nlinarith [Nat.mul_le_mul_left F.card (show 3*a+1≤F.card by omega),
    Nat.mul_le_mul_left (3*a) (show 3*a+1≤F.card by omega)]

def bucket (F : Finset ℕ) (L k : ℕ) : Finset ℕ := F.filter (fun x => x/L=k)

/-- The entire collection of bins shares one short-difference budget. -/
theorem bin_energy {S : Set ℕ} (d2 : DiffTwo S) {F : Finset ℕ}
    (sub : ∀ x∈F, x∈S) {L : ℕ} (hL : 0<L) (K : Finset ℕ) :
    ∑ k∈K, (bucket F L k).offDiag.card ≤ 4*L := by
  let E (k : ℕ) := (bucket F L k).offDiag
  have disj : (K : Set ℕ).PairwiseDisjoint E := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y⟩ hx hy
    exact ne ((mem_filter.mp (mem_offDiag.mp hx).1).2.symm.trans
      (mem_filter.mp (mem_offDiag.mp hy).1).2)
  have inc : K.biUnion E ⊆ nearby F L := by
    rintro ⟨x,y⟩ h
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp h
    obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hk
    obtain ⟨hx,kx⟩ := mem_filter.mp hx
    obtain ⟨hy,ky⟩ := mem_filter.mp hy
    have dx := Nat.mod_add_div x L
    have dy := Nat.mod_add_div y L
    rw [kx] at dx
    rw [ky] at dy
    have mx := Nat.mod_lt x hL
    have my := Nat.mod_lt y hL
    exact mem_nearby hx hy ne (by omega) (by omega)
  exact (card_biUnion disj).symm.le.trans ((card_le_card inc).trans (nearby_card d2 sub L))

end IndependentCoins489584.RankTwo

#print axioms IndependentCoins489584.RankTwo.forward_card
#print axioms IndependentCoins489584.RankTwo.bounded_size
#print axioms IndependentCoins489584.RankTwo.bin_energy
