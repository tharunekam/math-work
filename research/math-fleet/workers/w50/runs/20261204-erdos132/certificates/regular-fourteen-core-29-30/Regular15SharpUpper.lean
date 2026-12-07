import Regular15ActualOffsets

namespace Erdos132.RegularFifteenSharpUpper

open OddGridAxis OddGridSpectrum OddSignedOrbit OddOrbitPure PuncturedOddGrid
open PuncturedFifteenPopulation RegularFifteenPhysicalBanks RegularFifteenActualOffsets
open scoped Classical

private theorem nonunit {A B : Finset ℂ} {s : ℂ} (hs : s∈grid 15)
    (core : (grid 15).erase s⊆A) (cap : (palette A).card≤14)
    (base : B⊆grid 15) (b : ℝ) (inside : ∀ρ∈B,ρ*(b:ℂ)∈A)
    (outside : ∀ρ∈B,ρ*(b:ℂ)∉grid 15) (many : 1<B.card) : b^2≠1 := by
  classical
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  intro eq
  have p : (b-1)*(b+1)=0 := by nlinarith
  rcases mul_eq_zero.mp p with p|p
  · have e : b=1 := by linarith
    exact outside u hu (by simpa [e] using base hu)
  have e : b= -1 := by linarith
  obtain ⟨os,oi⟩ := PuncturedFifteenOrbit.old_bank primitive hs core
  have ri := radial_restored (by decide : 0<15) core base many b inside outside
  rw [e] at ri
  have dis := opposite_disjoint.mono_right (Finset.erase_subset 0 (chordBank 15))
  have empty := Finset.disjoint_iff_inter_eq_empty.mp dis
  have tr := traces_degree (by decide : 0<15) primitive
  have rs : (radial 15 (-1)).card=(traces 15).card := bank_size _ (by norm_num)
  have total := Finset.card_union_add_card_inter (radial 15 (-1)) ((chordBank 15).erase 0)
  rw [empty,Finset.card_empty,rs] at total
  have room := (Finset.card_le_card (Finset.union_subset ri oi)).trans cap
  omega

/-- The sharp cardinality upper bound for the actual punctured 15-gon.
Including the center improves it by one. -/
theorem population {A : Finset ℂ} {s : ℂ} (hs : s∈grid 15) (core : (grid 15).erase s⊆A)
    (cap : (palette A).card≤14) : A.card≤20 ∧ ((0:ℂ)∈A → A.card≤19) := by
  classical
  obtain ⟨b,cover⟩ := PuncturedFifteenOrbit.single_orbit primitive hs core cap
  let G := grid 15
  let V := insert 0 G
  let B := G.filter (fun ρ => ρ*(b:ℂ)∈A ∧ ρ*(b:ℂ)∉V)
  let X := B.image (fun ρ => ρ*(b:ℂ))
  have gs : G.card=15 := primitive.card_nthRootsFinset
  have base : B⊆G := Finset.filter_subset _ _
  have inA : ∀ρ∈B,ρ*(b:ℂ)∈A := fun _ h => (Finset.mem_filter.mp h).2.1
  have out : ∀ρ∈B,ρ*(b:ℂ)∉G := fun _ h x => (Finset.mem_filter.mp h).2.2 (Finset.mem_insert_of_mem x)
  have bn (many : 0<B.card) : b≠0 := by
    obtain ⟨u,hu⟩ := Finset.card_pos.mp many
    rintro rfl
    exact (Finset.mem_filter.mp hu).2.2 (by simp [V])
  have small : B.card≤5 := by
    by_contra! six
    exact observed_excess hs core cap base b (bn (by omega))
      (nonunit hs core cap base b inA out (by omega)) inA out 6 false
      (Or.inr ⟨rfl,rfl⟩) six (by simp)
  have smaller (cen : (0:ℂ)∈A) : B.card≤3 := by
    by_contra! four
    exact observed_excess hs core cap base b (bn (by omega))
      (nonunit hs core cap base b inA out (by omega)) inA out 4 true
      (Or.inl ⟨rfl,rfl⟩) four (fun _ => cen)
  have output {x : ℂ} (xa : x∈A) (xn : x≠0) (xo : x∉G) : x∈X := by
    have groupMem := (Finset.mem_union.mp ((Finset.mem_insert.mp (cover xa)).resolve_left xn)).resolve_left xo
    obtain ⟨u,hu,e⟩ := Finset.mem_image.mp groupMem
    have off : x∉V := fun h => (Finset.mem_insert.mp h).elim xn xo
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,e.symm ▸ xa,e.symm ▸ off⟩,e⟩
  have xc : X.card≤B.card := Finset.card_image_le
  have general : A⊆insert 0 (G∪X) := by
    intro x hx
    by_cases xn : x=0
    · exact Finset.mem_insert.mpr (Or.inl xn)
    apply Finset.mem_insert_of_mem
    by_cases xo : x∈G
    · exact Finset.mem_union_left _ xo
    · exact Finset.mem_union_right _ (output hx xn xo)
  have ic := (Finset.card_le_card general).trans (Finset.card_insert_le 0 (G∪X))
  have uc := Finset.card_union_le G X
  have withCenter (cen : (0:ℂ)∈A) : A.card≤19 := by have h := smaller cen;omega
  refine ⟨?_,withCenter⟩
  by_cases cen : (0:ℂ)∈A
  · have h := withCenter cen
    omega
  have tighter : A⊆G∪X := by
    intro x hx
    exact (Finset.mem_insert.mp (general hx)).resolve_left (fun e => cen (e ▸ hx))
  have h := Finset.card_le_card tighter
  omega

#print axioms population

end Erdos132.RegularFifteenSharpUpper
