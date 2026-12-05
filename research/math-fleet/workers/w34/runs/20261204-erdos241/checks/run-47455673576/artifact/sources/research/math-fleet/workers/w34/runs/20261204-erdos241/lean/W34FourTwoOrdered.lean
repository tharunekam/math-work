import W34FourTwoCount
import W34FourTwoPerm

/-!
# Covering six distinct ordered coordinates by proper four-against-two blocks
-/

open scoped BigOperators

namespace W34FourTwoOrdered

open W34Energy W34R4Interval W34FourTwoFamily W34FourTwoMatch W34FourTwoComplement
open W34FourTwoCount W34FourTwoInterval W34FourTwoPerm
open W34PackingFamily (Block)

def goodQuads (A : Finset ℕ) (t : ℤ) (p : ℕ × ℕ) : Finset Quad :=
  (pp A t p.1 p.2).biUnion (fun B =>
    (B.1 \ {p.1,p.2}).offDiag ×ˢ B.2.offDiag)

def goodSix (A : Finset ℕ) (t : ℤ) : Finset Six :=
  A.offDiag.sigma (goodQuads A t)

theorem card_goodQuads_le (A : Finset ℕ) (t : ℤ) (p : ℕ × ℕ) (hne : p.1 ≠ p.2) :
    (goodQuads A t p).card ≤ 4 * (pp A t p.1 p.2).card := by
  calc
    _ ≤ ∑ B ∈ pp A t p.1 p.2, ((B.1 \ {p.1,p.2}).offDiag ×ˢ B.2.offDiag).card :=
      Finset.card_biUnion_le
    _ = (pp A t p.1 p.2).card * 4 := by
      apply Finset.sum_const_nat
      intro B hB
      obtain ⟨hblk,hpair,_⟩ := mem_through.mp hB
      obtain ⟨_,_,hp,hq,_⟩ := mem_blocks.mp hblk
      rw [Finset.card_product, Finset.offDiag_card, Finset.offDiag_card,
        Finset.card_sdiff_of_subset hpair, Finset.card_pair hne, hp, hq]
    _ = _ := Nat.mul_comm _ _

theorem card_goodSix_le (A : Finset ℕ) (t : ℤ) :
    (goodSix A t).card ≤ 48 * (blocks A t).card := by
  rw [goodSix, Finset.card_sigma]
  calc
    _ ≤ ∑ p ∈ A.offDiag, 4 * (pp A t p.1 p.2).card := by
      apply Finset.sum_le_sum
      intro p hp
      exact card_goodQuads_le A t p (Finset.mem_offDiag.mp hp).2.2
    _ = _ := by rw [← Finset.mul_sum, sum_pp_card]; ring

theorem mem_goodSix_of_distinct {A : Finset ℕ} {t : ℤ} {p : Six}
    (hp : p ∈ fourTwoFiber A t)
    (hP : ∀ i j : Fin 4, i < j → pos p i ≠ pos p j)
    (hN : neg p 0 ≠ neg p 1)
    (hX : ∀ (i : Fin 4) (j : Fin 2), pos p i ≠ neg p j) : p ∈ goodSix A t := by
  rcases p with ⟨⟨a,b⟩,⟨⟨c,d⟩,⟨u,v⟩⟩⟩
  obtain ⟨ha,hb,hc,hd,hu,hv,hs⟩ := mem_fourTwoFiber.mp hp
  dsimp only at ha hb hc hd hu hv hs
  have hab : a ≠ b := hP 0 1 (by decide)
  have hac : a ≠ c := hP 0 2 (by decide)
  have had : a ≠ d := hP 0 3 (by decide)
  have hbc : b ≠ c := hP 1 2 (by decide)
  have hbd : b ≠ d := hP 1 3 (by decide)
  have hcd : c ≠ d := hP 2 3 (by decide)
  have huv : u ≠ v := hN
  have hau : a ≠ u := hX 0 0
  have hav : a ≠ v := hX 0 1
  have hbu : b ≠ u := hX 1 0
  have hbv : b ≠ v := hX 1 1
  have hcu : c ≠ u := hX 2 0
  have hcv : c ≠ v := hX 2 1
  have hdu : d ≠ u := hX 3 0
  have hdv : d ≠ v := hX 3 1
  let P : Finset ℕ := {a,b,c,d}
  let Q : Finset ℕ := {u,v}
  have hblock : (P,Q) ∈ blocks A t := by
    apply mem_blocks.mpr
    change P ⊆ A ∧ Q ⊆ A ∧ P.card = 4 ∧ Q.card = 2 ∧ Disjoint P Q ∧
      ((P.sum id : ℕ) : ℤ) - ((Q.sum id : ℕ) : ℤ) = t
    have hPsub : P ⊆ A := Finset.insert_subset_iff.mpr ⟨ha,
      Finset.insert_subset_iff.mpr ⟨hb,Finset.insert_subset_iff.mpr ⟨hc,
        Finset.singleton_subset_iff.mpr hd⟩⟩⟩
    have hQsub : Q ⊆ A := Finset.insert_subset_iff.mpr ⟨hu,Finset.singleton_subset_iff.mpr hv⟩
    refine ⟨hPsub, hQsub, ?_, Finset.card_pair huv, ?_, ?_⟩
    · simp [P,hab,hac,had,hbc,hbd,hcd]
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      simp only [P,Q, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> tauto
    · simp [P,Q,hab,hac,had,hbc,hbd,hcd,huv]
      omega
  have hthrough : (P,Q) ∈ pp A t a b := mem_through.mpr ⟨hblock,
    by simp [P], Finset.empty_subset _⟩
  apply Finset.mem_sigma.mpr
  refine ⟨Finset.mem_offDiag.mpr ⟨ha,hb,hab⟩, Finset.mem_biUnion.mpr ?_⟩
  refine ⟨(P,Q), hthrough, Finset.mem_product.mpr ?_⟩
  change (c,d) ∈ (P \ {a,b}).offDiag ∧ (u,v) ∈ Q.offDiag
  refine ⟨Finset.mem_offDiag.mpr ⟨?_,?_,hcd⟩,
    Finset.mem_offDiag.mpr ⟨by simp [Q],by simp [Q],huv⟩⟩
  · simp [P,Ne.symm hac,Ne.symm hbc]
  · simp [P,Ne.symm had,Ne.symm hbd]

end W34FourTwoOrdered
