import TorsionPhysicalDensity

namespace Erdos132.WeightedOldNeighbors

open OddGridAxis OddGridSpectrum OddOrbitPure PhysicalOddSpokes
open TorsionRowsPhysical TorsionOldBanks TorsionBankSymmetries
open scoped Classical ComplexConjugate BigOperators

noncomputable def targets (q : ℕ) (p v : ℂ) : Finset ℂ :=
  ((grid q).filter fun x => sqd p (v*x) ∈ positiveOld q).image (v*·)

theorem targets_four {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q)
    (cop : Nat.Coprime 2 q) (three : 2<q) {p v : ℂ} (pn : p≠0) (vn : v≠0)
    (off : ‖p‖≠1) : (targets q p v).card≤4 := by
  classical
  have pos : 0<q := by omega
  apply Finset.card_image_le.trans
  apply TraceGalois.four_old_offsets hz cop three p v pn vn (Or.inl off)
  intro x hx
  obtain ⟨xg,old⟩ := Finset.mem_filter.mp hx
  obtain ⟨y,yg,eq⟩ := old_witness pos (Finset.mem_of_mem_erase old)
  exact ⟨(mem_grid pos).mp xg,y,(mem_grid pos).mp yg,
    (UnitShellRarity.true_square (d:=dist 1 y) dist_nonneg).mp eq⟩

theorem target_mem {q : ℕ} {p v y x : ℂ} (hx : x∈grid q) (xy : y=x*v)
    (hit : sqd p y∈positiveOld q) : y∈targets q p v := by
  classical
  have e : v*x=y := (mul_comm v x).trans xy.symm
  exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by simpa only [e] using hit⟩,e⟩

/-- Quotient representatives for nonzero sites. Both conjugate ordinary
cosets are included except for the marked class, which needs only one. -/
theorem row {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q)
    (cop : Nat.Coprime 2 q) (three : 2<q) (A G : Finset ℂ) {b : ℂ}
    (hb : b∈G) (bg : b∈grid q) (nz : ∀v∈G,v≠0)
    (cover : ∀y∈A,y≠0 → ∃v∈G,related q v y)
    {p : ℂ} (pn : p≠0) (off : ‖p‖≠1) :
    (A.filter fun y => sqd p y∈positiveOld q).card≤4*(2*G.card-1)+1 := by
  classical
  have pos : 0<q := by omega
  let H := G.erase b
  let V := G ∪ H.image (fun v => conj v)
  have ng : ∀v∈V,v≠0 := by
    intro v hv
    rcases Finset.mem_union.mp hv with h|h
    · exact nz v h
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
      exact TorsionWaste.conj_ne (nz w (Finset.mem_of_mem_erase hw))
  have vc : V.card≤2*G.card-1 := by
    have eu := Finset.card_union_le G (H.image (fun v => conj v))
    have im : (H.image (fun v => conj v)).card≤H.card := Finset.card_image_le
    have er : H.card+1=G.card := Finset.card_erase_add_one hb
    change (G∪H.image (fun v => conj v)).card≤_
    omega
  have sub : (A.filter fun y => sqd p y∈positiveOld q) ⊆
      insert 0 (V.biUnion (targets q p)) := by
    intro y hy
    obtain ⟨ha,old⟩ := Finset.mem_filter.mp hy
    by_cases zd : y=0
    · exact Finset.mem_insert.mpr (Or.inl zd)
    apply Finset.mem_insert_of_mem
    obtain ⟨v,hv,x,xq,xy⟩ := cover y ha zd
    have xg := (mem_grid pos).mpr xq
    rcases xy with direct|reverse
    · exact Finset.mem_biUnion.mpr ⟨v,Finset.mem_union_left _ hv,target_mem xg direct old⟩
    · by_cases vb : v=b
      · subst v
        have bn := nz b hb
        have yg : y^q=1 := by
          rw [reverse,mul_pow,xq,(mem_grid pos).mp (root_conj pos bg),one_mul]
        have root : y/b∈grid q := (mem_grid pos).mpr (by rw [div_pow,yg,(mem_grid pos).mp bg,div_one])
        have prod : y=(y/b)*b := by field_simp [bn]
        exact Finset.mem_biUnion.mpr ⟨b,Finset.mem_union_left _ hb,target_mem root prod old⟩
      · have cv : conj v∈V := Finset.mem_union_right _ (Finset.mem_image_of_mem _
          (Finset.mem_erase.mpr ⟨vb,hv⟩))
        exact Finset.mem_biUnion.mpr ⟨conj v,cv,target_mem xg reverse old⟩
  have count := Finset.card_le_card sub
  have ins := Finset.card_insert_le (0:ℂ) (V.biUnion (targets q p))
  have union : (V.biUnion (targets q p)).card≤V.card*4 :=
    Finset.card_biUnion_le_card_mul V (targets q p) 4 (fun v h =>
      targets_four hz cop three pn (ng v h) off)
  omega

#print axioms targets_four
#print axioms target_mem
#print axioms row

end Erdos132.WeightedOldNeighbors