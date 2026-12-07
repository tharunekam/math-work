import TorsionWaste
import TorsionDensityBudget

namespace Erdos132.TorsionPhysicalDensity

open OddGridAxis OddGridSpectrum OddOrbitPure OddRealRarity PhysicalOddSpokes TorsionRowsPhysical
open TorsionOldBanks TorsionBankSymmetries TorsionWaste
open scoped Classical BigOperators

theorem palette_mono {A B : Finset ℂ} (sub : B⊆A) : palette B⊆palette A := by
  intro d hd
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨x,y,ne⟩ := Finset.mem_offDiag.mp he
  exact Finset.mem_image.mpr ⟨e,Finset.mem_offDiag.mpr ⟨sub x,sub y,ne⟩,rfl⟩

theorem marked_count {q : ℕ} (pos : 0<q) {B : Finset ℂ} (sub : B⊆grid q) {b : ℂ} (hb : b∈B) :
    B.card≤2*(palette B).card+1 := by
  classical
  have circle : ∀x∈B,‖x‖=1 := fun x hx => unit_of_root pos.ne' ((mem_grid pos).mp (sub hx))
  let T := B.erase b
  have maps : Set.MapsTo (sqd b) (↑T : Set ℂ) (↑(palette B) : Set ℂ) := by
    intro x hx
    obtain ⟨ne,xb⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_image.mpr ⟨(b,x),Finset.mem_offDiag.mpr ⟨hb,xb,Ne.symm ne⟩,rfl⟩
  have bound : T.card≤2*(palette B).card := calc
    _ = ∑ d∈palette B,(T.filter (fun x => sqd b x=d)).card := Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _d∈palette B,(2:ℕ) := Finset.sum_le_sum (fun d _ =>
      UnitShellRarity.two_neighbors T (fun _ h => circle _ (Finset.mem_of_mem_erase h))
        (nonzero_of_unit (circle b hb)) d)
    _ = _ := by simp [Nat.mul_comm]
  have restore : T.card+1=B.card := Finset.card_erase_add_one hb
  omega

theorem spoiled {q : ℕ} (pos : 0<q) (odd : Odd q) (A B G : Finset ℂ)
    (gridB : B⊆grid q) (bA : B⊆A)
    (cover : ∀x∈A,x≠0 → ∃p∈G,related q p x) :
    palette B⊆rare A∪losses (bad q) G := by
  classical
  have missing : (1:ℂ)∉chordBank q := by
    obtain ⟨k,hk⟩ := odd
    have h : q=2*k+1 := by omega
    rw [h]
    exact radial_missing k
  intro a ha
  obtain ⟨⟨s,t⟩,off,realize⟩ := Finset.mem_image.mp ha
  have raw : sqd s t=a := realize
  obtain ⟨sb,tb,st⟩ := Finset.mem_offDiag.mp off
  have oldbank : a∈chordBank q := by rw [←raw];exact grid_label pos (gridB sb) (gridB tb)
  have an : a≠0 := by
    rw [←raw]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero _ ((dist_pos.mpr st).ne'))
  have old : a∈positiveOld q := Finset.mem_erase.mpr ⟨an,oldbank⟩
  by_cases lost : a∈losses (bad q) G
  · exact Finset.mem_union_right _ lost
  · apply Finset.mem_union_left
    have d1 : dist s t≠1 := by
      intro d
      apply missing
      have a1 : a=1 := by rw [←raw];simp [sqd,d]
      simpa only [a1] using oldbank
    have seen := palette_mono bA ha
    rw [←raw] at seen ⊢
    apply UnitShellRarity.rare_chord A dist_nonneg d1 seen
    intro x xa y ya _ xn yn eq
    by_contra nu
    obtain ⟨p,pg,rx⟩ := cover x xa xn
    obtain ⟨v,vg,ry⟩ := cover y ya yn
    have same : sqd x y=a := ((UnitShellRarity.true_square (d:=dist s t) dist_nonneg).mpr eq).trans raw
    have badmem := covers pos rx ry nu (show sqd x y∈positiveOld q by simpa only [same] using old)
    exact lost (Finset.mem_biUnion.mpr ⟨p,pg,Finset.mem_biUnion.mpr ⟨v,vg,by simpa only [same] using badmem⟩⟩)

theorem geometry {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    (cop : Nat.Coprime 2 q) (three : 2<q) (A B : Finset ℂ) (gridB : B⊆grid q)
    (bA : B⊆A) (occupied : B.Nonempty) :
    ∃g : ℕ,1≤g ∧ B.card≤2*(palette B).card+1 ∧
      (palette B).card≤(rare A).card+(g-1)*(4*g+1) ∧
      B.card^2*g≤((palette A).card+1)*(2*B.card+8*(g-1)) := by
  classical
  have pos : 0<q := by omega
  obtain ⟨b,hb⟩ := occupied
  have bu := unit_of_root pos.ne' ((mem_grid pos).mp (gridB hb))
  obtain ⟨G,bG,gA,nz,apart,cover⟩ :=
    TorsionRepresentatives.physical pos A (bA hb) (nonzero_of_unit bu)
  have gpos : 0<G.card := Finset.card_pos.mpr ⟨b,bG⟩
  refine ⟨G.card,gpos,marked_count pos gridB hb,?_,incidence hz cop three A B G gridB bA gA nz apart gpos⟩
  let U := G.erase b
  have back : insert b U=G := Finset.insert_erase bG
  have one : U.card+1=G.card := Finset.card_erase_add_one bG
  have non (p : ℂ) (hp : p∈U) := nz p (Finset.mem_of_mem_erase hp)
  have waste := count (bad q) (bad_swap pos) b U (by simp [bad,bu])
    (fun p hp => five hz odd cop three (non p hp))
    (fun p hp => four_base hz cop three (gridB hb) (non p hp))
    (fun p hp v hv => eight hz cop three (non p hp) (non v hv))
  rw [back] at waste
  have lost := (Finset.card_le_card (spoiled pos odd A B G gridB bA cover)).trans (Finset.card_union_le _ _)
  have aa : G.card-1=U.card := by omega
  rw [aa,←one]
  nlinarith

#print axioms marked_count
#print axioms spoiled
#print axioms geometry

end Erdos132.TorsionPhysicalDensity