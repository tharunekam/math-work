import Mathlib

namespace Erdos132.VerticalFarCompression

abbrev Pair := ℕ × ℕ

def pairs (n : ℕ) : Finset Pair :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun e => e.1 < e.2

def far (n d : ℕ) : Finset Pair :=
  (pairs n).filter fun e => e.1+d < e.2

def horizontal (n : ℕ) (level : ℕ → ℝ) : Finset Pair :=
  (pairs n).filter fun e => level e.1=level e.2

theorem mem_pairs {n x y : ℕ} : (x,y) ∈ pairs n ↔ x<y ∧ y<n := by
  simp only [pairs,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

theorem mem_far {n d x y : ℕ} : (x,y) ∈ far n d ↔ x+d<y ∧ y<n := by
  simp only [far,Finset.mem_filter,mem_pairs]
  omega

theorem pair_mass (n : ℕ) : 2*(pairs n).card=n*(n-1) := by
  classical
  have maps : Set.MapsTo Prod.snd ((pairs n : Finset Pair) : Set Pair)
      ((Finset.range n : Finset ℕ) : Set ℕ) := by
    intro e he
    exact (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
  have row (y : ℕ) (hy : y ∈ Finset.range n) :
      ((pairs n).filter fun e => e.2=y).card=y := by
    let B := (pairs n).filter fun e => e.2=y
    have rowle : B.card ≤ (Finset.range y).card := by
      apply Finset.card_le_card_of_injOn Prod.fst
      · intro e he
        have h := Finset.mem_filter.mp he
        exact Finset.mem_range.mpr (h.2 ▸ (Finset.mem_filter.mp h.1).2)
      · intro e he f hf eq
        exact Prod.ext eq ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm)
    have back : (Finset.range y).card ≤ B.card := by
      apply Finset.card_le_card_of_injOn (fun x : ℕ => (x,y))
      · intro x hx
        exact Finset.mem_filter.mpr ⟨mem_pairs.mpr ⟨Finset.mem_range.mp hx,Finset.mem_range.mp hy⟩,rfl⟩
      · intro x hx z hz eq
        exact congrArg Prod.fst eq
    simpa only [Finset.card_range] using le_antisymm rowle back
  have mass : (pairs n).card=∑ y ∈ Finset.range n, y := by
    rw [Finset.card_eq_sum_card_fiberwise maps]
    exact Finset.sum_congr rfl row
  rw [mass,Nat.mul_comm 2]
  exact Finset.sum_range_id_mul_two n

theorem far_mass (n d : ℕ) : 2*(far n d).card=(n-d)*(n-d-1) := by
  have first : (far n d).card≤(pairs (n-d)).card := by
    apply Finset.card_le_card_of_injOn (fun e : Pair => (e.1,e.2-d))
    · intro ⟨x,y⟩ he
      obtain ⟨xy,yn⟩ := mem_far.mp he
      apply mem_pairs.mpr
      omega
    · intro ⟨x,y⟩ he ⟨z,w⟩ hf eq
      have h := mem_far.mp he
      have j := mem_far.mp hf
      simp only [Prod.mk.injEq] at eq ⊢
      omega
  have back : (pairs (n-d)).card≤(far n d).card := by
    apply Finset.card_le_card_of_injOn (fun e : Pair => (e.1,e.2+d))
    · intro ⟨x,y⟩ he
      have h := mem_pairs.mp he
      apply mem_far.mpr
      omega
    · intro ⟨x,y⟩ he ⟨z,w⟩ hf eq
      simp only [Prod.mk.injEq] at eq ⊢
      omega
  rw [le_antisymm first back]
  exact pair_mass _

def lower (d : ℕ) (e : Pair) : Pair := (e.1,e.2-d)
def upper (d : ℕ) (e : Pair) : Pair := (e.1+d,e.2)

def code (d : ℕ) (q : Pair × Bool) : Pair :=
  if q.2 then upper d q.1 else lower d q.1

/-- The lower-half and upper-half copies are separately injective and disjoint. -/
theorem two_copies (U H : Finset Pair) (n d : ℕ) (half : n≤2*d)
    (spread : U ⊆ far n d)
    (compressed : ∀ e ∈ U, lower d e∈H ∧ upper d e∈H) :
    2*U.card ≤ H.card := by
  classical
  let C := U ×ˢ (Finset.univ : Finset Bool)
  have inj : C.card≤H.card := by
    apply Finset.card_le_card_of_injOn (code d)
    · intro ⟨e,b⟩ hp
      have facts := compressed e (Finset.mem_product.mp hp).1
      cases b <;> simp [code,facts]
    · intro ⟨⟨x,y⟩,b⟩ hp ⟨⟨z,w⟩,c⟩ hq eq
      have xy := mem_far.mp (spread (Finset.mem_product.mp hp).1)
      have zw := mem_far.mp (spread (Finset.mem_product.mp hq).1)
      cases b <;> cases c <;> simp [code,upper,lower] at eq ⊢ <;> omega
  simpa [C,Nat.mul_comm] using inj

/-- Two half-open blocks for an unsafe gap determine both horizontal copies.
The maps l and r give the inclusive lower and exclusive upper rank boundaries. -/
theorem unsafe_compression (n d : ℕ) (half : n≤2*d) (level : ℕ → ℝ)
    (l r : ℕ → ℕ) (inside : ∀ x<n, l x≤x ∧ x<r x)
    (block : ∀ x<n, ∀ y, l x≤y → y<r x → level y=level x)
    (U : Finset Pair) (spread : U ⊆ far n d)
    (crossing : ∀ e ∈ U, l e.2<l e.1+d ∧ r e.2<r e.1+d) :
    2*U.card ≤ (horizontal n level).card := by
  apply two_copies U _ n d half spread
  intro e he
  obtain ⟨x,y⟩ := e
  obtain ⟨distance,last⟩ := mem_far.mp (spread he)
  have xn : x<n := by omega
  have first := inside x xn
  have second := inside y last
  obtain ⟨lc,rc⟩ := crossing _ he
  change l y<l x+d at lc
  change r y<r x+d at rc
  constructor
  · apply Finset.mem_filter.mpr
    refine ⟨mem_pairs.mpr ⟨?_,?_⟩,?_⟩
    · omega
    · omega
    · exact (block x xn (y-d) (by omega) (by omega)).symm
  · apply Finset.mem_filter.mpr
    refine ⟨mem_pairs.mpr ⟨?_,?_⟩,?_⟩
    · exact distance
    · exact last
    · exact block y last (x+d) (by omega) (by omega)

/-- The compressed unsafe edges pay twice into the same-level part. -/
theorem safe_budget {F U H S : Finset Pair} (bad : U⊆F)
    (old : H⊆S) (rest : F \ U⊆S) (separate : Disjoint H F)
    (charged : 2*U.card≤H.card) : 2*F.card+H.card≤2*S.card := by
  have ds : Disjoint H (F \ U) := separate.mono_right Finset.sdiff_subset
  have mass := Finset.card_le_card (Finset.union_subset old rest)
  rw [Finset.card_union_of_disjoint ds,Finset.card_sdiff_of_subset bad] at mass
  have sub := Finset.card_le_card bad
  omega

#print axioms pair_mass
#print axioms far_mass
#print axioms two_copies
#print axioms unsafe_compression
#print axioms safe_budget

end Erdos132.VerticalFarCompression
