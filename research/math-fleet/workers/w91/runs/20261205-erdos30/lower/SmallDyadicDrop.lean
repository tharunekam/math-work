import ExactDoublingObstruction

/-! Six marks in sixteen sites would give nine short differences with total at most 43. -/

namespace W91.SmallDyadicDrop

open Finset W91.ExactDoublingObstruction

private def shortPair : Fin 9 → Fin 6 × Fin 6
  | ⟨0,_⟩ => (1,0)
  | ⟨1,_⟩ => (2,1)
  | ⟨2,_⟩ => (3,2)
  | ⟨3,_⟩ => (4,3)
  | ⟨4,_⟩ => (5,4)
  | ⟨5,_⟩ => (2,0)
  | ⟨6,_⟩ => (3,1)
  | ⟨7,_⟩ => (4,2)
  | _ => (5,3)

private theorem pair_injective : Function.Injective shortPair := by decide
private theorem pair_ordered : ∀ i, (shortPair i).2 < (shortPair i).1 := by decide

private theorem no_six {B : Finset ℕ} (hB : B.card = 6)
    (hsub : B ⊆ Icc 1 16) (hS : IsSidon (B : Set ℕ)) : False := by
  let e := B.orderIsoOfFin hB
  let g (i : Fin 6) : ℕ := e i
  have hg : StrictMono g := fun _ _ hij => e.strictMono hij
  have hmem (i : Fin 6) : g i ∈ B := (e i).2
  let d (i : Fin 9) := g (shortPair i).1 - g (shortPair i).2
  have hd : Function.Injective d := by
    intro i j hij
    obtain ⟨h₁,h₂⟩ := Finset.IsSidon.eq_of_tsub hS (hmem _) (hmem _) (hmem _) (hmem _)
      (hg (pair_ordered i)) (hg (pair_ordered j)) hij
    exact pair_injective (Prod.ext (hg.injective h₁) (hg.injective h₂))
  have hlow := W91.CanonicalLindstrom.sum_ge_tri (univ.image d) (fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    have hi := hg (pair_ordered i)
    dsimp only [d]
    omega)
  rw [card_image_of_injective _ hd, card_univ, Fintype.card_fin,
    sum_image (fun _ _ _ _ h => hd h)] at hlow
  have hsum : (∑ i : Fin 9, d i) =
      d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7 + d 8 := by
    simp [Fin.sum_univ_succ, Nat.add_assoc]
  rw [hsum] at hlow
  change 9*(9+1) ≤ 2*((g 1-g 0)+(g 2-g 1)+(g 3-g 2)+(g 4-g 3)+(g 5-g 4)+
    (g 2-g 0)+(g 3-g 1)+(g 4-g 2)+(g 5-g 3)) at hlow
  have h0 := (mem_Icc.mp (hsub (hmem 0))).1
  have h5 := (mem_Icc.mp (hsub (hmem 5))).2
  have h01 := hg (show (0:Fin 6) < 1 by decide)
  have h12 := hg (show (1:Fin 6) < 2 by decide)
  have h23 := hg (show (2:Fin 6) < 3 by decide)
  have h34 := hg (show (3:Fin 6) < 4 by decide)
  have h45 := hg (show (4:Fin 6) < 5 by decide)
  omega

theorem h_sixteen_eq_five : (Icc 1 16 : Finset ℕ).maxSidonSubsetCard = 5 := by
  apply le_antisymm
  · unfold Finset.maxSidonSubsetCard
    apply Finset.sup_le
    intro A hA
    obtain ⟨hsub, hS⟩ := mem_filter.mp hA
    by_contra! hgt
    obtain ⟨B, hBA, hB⟩ := exists_subset_card_eq (show 6 ≤ A.card by omega)
    exact no_six hB (hBA.trans (mem_powerset.mp hsub)) (Set.IsSidon.subset hS (fun _ hx => hBA hx))
  · let A : Finset ℕ := {1,2,5,10,16}
    have hsub : A ⊆ Icc 1 16 := by decide
    have hs : IsSidon (A : Set ℕ) := by decide
    have hc : A.card = 5 := by decide
    rw [← hc]
    unfold Finset.maxSidonSubsetCard
    exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hsub,hs⟩)

/-- A particular strict doubling drop occurs at m=2. -/
theorem drop_at_two : squareSize (2*2) < 2*squareSize 2 := by
  have hsmall : 3 ≤ squareSize 2 :=
    W38.PrimePowerEmptyArc.prime_power_square_predecessor 3 1 (by decide) (by decide) (by decide)
  have hbig : squareSize (2*2) = 5 := h_sixteen_eq_five
  omega

end W91.SmallDyadicDrop
