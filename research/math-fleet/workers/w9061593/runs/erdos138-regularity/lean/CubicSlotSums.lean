import CubicUnique

namespace E138Regularity.Straightening

open Finset
open scoped BigOperators

abbrev SlotLabel := ℕ × ℕ × ℤ

noncomputable def labels (L r W : ℕ) : Finset SlotLabel :=
  range ((L-1)/(r*W)+1) ×ˢ (range r ×ˢ Icc (-1:ℤ) 1)

def slotCoords (l : SlotLabel) (u : ℕ) : ℕ × ℕ × ℕ := (l.1,l.2.1,u)

def slotPositions (a c p d M : ℤ) (L r W : ℕ) (l : SlotLabel) : Finset ℕ :=
  (range W).filter (fun u : ℕ =>
    gridPosition r W (slotCoords l u) < L ∧
      1 ≤ liftedValue a c p d r W (slotCoords l u) l.2.2 ∧
      liftedValue a c p d r W (slotCoords l u) l.2.2 ≤ M)

theorem labels_bound {L r W : ℕ} (hW : 0 < W) (rW : r ≤ W) (short : L < (W+1)^2) :
    (labels L r W).card ≤ 6*W+6 := by
  have h := blocks_card_bound hW rW short
  have card3 : (Icc (-1:ℤ) 1).card = 3 := by decide
  simp only [labels, card_product, card_range,card3]
  rw [← Nat.mul_assoc]
  omega

theorem slot_interval (a c p d M : ℤ) (L r W : ℕ) (l : SlotLabel) :
    slotPositions a c p d M L r W l = ∅ ∨ ∃ b e, b ≤ e ∧ e < W ∧
      slotPositions a c p d M L r W l = Icc b e := by
  let x := blockStart a c p r W (slotCoords l 0)
  have eq : slotPositions a c p d M L r W l =
      (range W).filter (fun u : ℕ => l.2.1+r*(u+W*l.1)<L ∧
        l.2.2*p+1 ≤ x+(u:ℤ)*d ∧ x+(u:ℤ)*d ≤ l.2.2*p+M) := by
    ext u
    change (u ∈ (range W).filter (fun j : ℕ => l.2.1+r*(j+W*l.1)<L ∧
      1 ≤ x+(j:ℤ)*d-l.2.2*p ∧ x+(j:ℤ)*d-l.2.2*p ≤ M)) ↔ _
    simp only [mem_filter]
    constructor
    · rintro ⟨hw,hj,hlo,hhi⟩
      exact ⟨hw,hj,by linarith,by linarith⟩
    · rintro ⟨hw,hj,hlo,hhi⟩
      exact ⟨hw,hj,by linarith,by linarith⟩
  rw [eq]
  exact supported_piece L r W l.1 l.2.1 x d l.2.2 p M

/-- The full supported scalar or complex sum over one translate is exactly
the sum over the at most 6W+6 ordinary index pieces. -/
theorem sum_slots {V : Type*} [AddCommMonoid V] (f : ℕ → V)
    {a c p t d M : ℤ} {L r W : ℕ}
    (hp : 0 < p) (hM : M < p) (hr : 0 < r) (hW : 0 < W)
    (eqn : (r:ℤ)*c=t*p+d) (short : |d| * ((W:ℤ)+1) ≤ p) :
    (∑ l ∈ labels L r W, ∑ u ∈ slotPositions a c p d M L r W l,
      f (gridPosition r W (slotCoords l u))) =
      ∑ j ∈ (range L).filter (fun j : ℕ => 1 ≤ (a+(j:ℤ)*c)%p ∧ (a+(j:ℤ)*c)%p ≤ M), f j := by
  classical
  let C := labels L r W
  let F := slotPositions a c p d M L r W
  let J := (range L).filter (fun j : ℕ => 1 ≤ (a+(j:ℤ)*c)%p ∧ (a+(j:ℤ)*c)%p ≤ M)
  let original (s : Σ _ : SlotLabel, ℕ) := gridPosition r W (slotCoords s.1 s.2)
  let encoded (s : Σ _ : SlotLabel, ℕ) : (ℕ×ℕ×ℕ)×ℤ := (slotCoords s.1 s.2,s.1.2.2)
  let decode (z : (ℕ×ℕ×ℕ)×ℤ) : Σ _ : SlotLabel, ℕ := ⟨(z.1.1,z.1.2.1,z.2),z.1.2.2⟩
  have left (s) : decode (encoded s) = s := by rcases s with ⟨⟨b,v,n⟩,u⟩; rfl
  have right (z) : encoded (decode z) = z := by rcases z with ⟨⟨b,v,u⟩,n⟩; rfl
  let ok (j : ℕ) (z : (ℕ×ℕ×ℕ)×ℤ) := (gridRange L r W z.1 ∧ j=gridPosition r W z.1) ∧
    -1 ≤ z.2 ∧ z.2 ≤ 1 ∧
      1 ≤ liftedValue a c p d r W z.1 z.2 ∧ liftedValue a c p d r W z.1 z.2 ≤ M
  have mem (s : Σ _ : SlotLabel, ℕ) (j : ℕ) :
      (s ∈ C.sigma F ∧ original s = j) ↔ j<L ∧ ok j (encoded s) := by
    rcases s with ⟨⟨b,v,n⟩,u⟩
    let z : ℕ×ℕ×ℕ := (b,v,u)
    let l : SlotLabel := (b,v,n)
    have rangeMem : l ∈ C ↔ b < (L-1)/(r*W)+1 ∧ v < r ∧ -1≤n ∧ n≤1 := by
      simp only [C,l,labels,mem_product,mem_range,mem_Icc]
    have posMem : u ∈ F l ↔ u < W ∧ gridPosition r W z < L ∧
        1 ≤ liftedValue a c p d r W z n ∧ liftedValue a c p d r W z n ≤ M := by
      change (u ∈ (range W).filter _) ↔ _
      rw [mem_filter,mem_range]
      rfl
    change (((⟨l,u⟩ : Σ _ : SlotLabel, ℕ) ∈ C.sigma F) ∧ gridPosition r W z = j) ↔
      j<L ∧ ((b < (L-1)/(r*W)+1 ∧ v<r ∧ u<W) ∧ j=gridPosition r W z) ∧
      -1≤n ∧ n≤1 ∧ 1≤liftedValue a c p d r W z n ∧ liftedValue a c p d r W z n≤M
    rw [mem_sigma,rangeMem,posMem]
    constructor
    · rintro ⟨⟨⟨hb,hv,hn0,hn1⟩,hu,hL,lo,hi⟩,rfl⟩
      exact ⟨hL,⟨⟨hb,hv,hu⟩,rfl⟩,hn0,hn1,lo,hi⟩
    · rintro ⟨hL,⟨⟨hb,hv,hu⟩,rfl⟩,hn0,hn1,lo,hi⟩
      exact ⟨⟨⟨hb,hv,hn0,hn1⟩,hu,hL,lo,hi⟩,rfl⟩
  have hits (s : Σ _ : SlotLabel, ℕ) (hs : s ∈ C.sigma F) : original s ∈ J := by
    obtain ⟨hL,⟨_,hn0,hn1,hl,hh⟩⟩ := (mem s _).mp ⟨hs,rfl⟩
    let z := encoded s
    have hrem : (blockStart a c p r W z.1+(z.1.2.2:ℤ)*d)%p =
        liftedValue a c p d r W z.1 z.2 := by
      let y := blockStart a c p r W z.1 + (z.1.2.2:ℤ)*d
      change y%p=y-z.2*p
      calc y%p = ((y-z.2*p)+z.2*p)%p := congrArg (fun w : ℤ => w%p) (by ring)
           _ = (y-z.2*p)%p := Int.add_mul_emod_self_right _ _ _
           _ = y-z.2*p := Int.emod_eq_of_lt (by exact le_trans (by decide : (0:ℤ) ≤ 1) hl) (hh.trans_lt hM)
    exact mem_filter.mpr ⟨mem_range.mpr hL,by
      change 1 ≤ (a+(gridPosition r W z.1:ℤ)*c)%p ∧ (a+(gridPosition r W z.1:ℤ)*c)%p ≤ M
      rw [index_residue a c p t d r W z.1 eqn,hrem]
      exact ⟨hl,hh⟩⟩
  have unique (j : ℕ) (hj : j ∈ J) : ∃! z, ok j z := by
    obtain ⟨h,hitsJ⟩ := mem_filter.mp hj
    exact unique_supported_code hp hM hr hW (mem_range.mp h) eqn short hitsJ
  change (∑ l ∈ C, ∑ u ∈ F l, f (original ⟨l,u⟩)) = ∑ j ∈ J, f j
  rw [sum_sigma']
  refine sum_bij (fun s _ => original s) hits ?_ ?_ (fun _ _ => rfl)
  · intro s hs t' ht hst
    have un := unique (original s) (hits s hs)
    have eq := un.unique ((mem s _).mp ⟨hs,rfl⟩).2 ((mem t' _).mp ⟨ht,hst.symm⟩).2
    exact (left s).symm.trans ((congrArg decode eq).trans (left t'))
  · intro j hj
    obtain ⟨z,hz,_⟩ := unique j hj
    have hrange := mem_range.mp (mem_filter.mp hj).1
    have hslot := (mem (decode z) j).mpr ⟨hrange,by simpa only [right] using hz⟩
    exact ⟨decode z,hslot.1,hslot.2⟩

end E138Regularity.Straightening
