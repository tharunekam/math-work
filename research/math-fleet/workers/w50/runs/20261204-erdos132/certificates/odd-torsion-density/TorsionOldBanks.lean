import OddChordProducts
import TwoCosetOldOffsets
import UnitShellRarity

namespace Erdos132.TorsionOldBanks

open OddGridAxis OddGridSpectrum OddOrbitPure PhysicalOddSpokes
open scoped ComplexConjugate Classical

noncomputable def positiveOld (q : ℕ) := (chordBank q).erase 0
noncomputable def offsets (q : ℕ) (p v : ℂ) := (grid q).image (fun x => sqd p (v*x))
noncomputable def exceptional (q : ℕ) (p v : ℂ) := positiveOld q ∩ offsets q p v

theorem old_witness {q : ℕ} (pos : 0<q) {d : ℂ} (old : d∈chordBank q) :
    ∃y∈grid q,d=sqd 1 y := by
  obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp old
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp ht
  change 2+(-1)*trc y=d at eq
  have oneG : (1:ℂ)∈grid q := (mem_grid pos).mpr (one_pow q)
  refine ⟨y,hy,?_⟩
  rw [symmetric 1 y,(grid_squared pos hy oneG).1,div_one]
  linear_combination -eq

theorem four {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Nat.Coprime 2 q)
    (three : 2<q) {p v : ℂ} (pn : p≠0) (vn : v≠0) (nu : ‖p‖≠1 ∨ ‖v‖≠1) :
    (exceptional q p v).card≤4 := by
  classical
  have pos : 0<q := by omega
  let X := (grid q).filter (fun x => sqd p (v*x)∈positiveOld q)
  have sub : exceptional q p v⊆X.image (fun x => sqd p (v*x)) := by
    intro d hd
    obtain ⟨old,seen⟩ := Finset.mem_inter.mp hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp seen
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,old⟩,rfl⟩
  have count : X.card≤4 := by
    apply TraceGalois.four_old_offsets hz odd three p v pn vn nu
    intro x hx
    obtain ⟨xg,old⟩ := Finset.mem_filter.mp hx
    obtain ⟨y,yg,eq⟩ := old_witness pos (Finset.mem_of_mem_erase old)
    exact ⟨(mem_grid pos).mp xg,y,(mem_grid pos).mp yg,
      (UnitShellRarity.true_square (d:=dist 1 y) dist_nonneg).mp eq⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans count)

theorem normalize {q : ℕ} (pos : 0<q) {x y : ℂ} (hx : x∈grid q) (hy : y∈grid q)
    (p v : ℂ) : sqd (p*x) (v*y)∈offsets q p v := by
  have xr := (mem_grid pos).mp hx
  have yr := (mem_grid pos).mp hy
  have unit := unit_of_root pos.ne' xr
  have xn := nonzero_of_unit unit
  refine Finset.mem_image.mpr ⟨y/x,(mem_grid pos).mpr (by rw [div_pow,yr,xr,div_one]),?_⟩
  have factor : p*x-v*y=(p-v*(y/x))*x := by field_simp [xn] <;> ring
  simp only [sqd,dist_eq_norm]
  rw [factor,norm_mul,unit,mul_one]

theorem same_coset {q : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (odd : Odd q)
    {p : ℂ} (pn : p≠0) (nu : ‖p‖≠1) : (exceptional q p p).card≤1 := by
  classical
  have pos : 0<q := Nat.pos_of_ne_zero (NeZero.ne q)
  let s : ℂ := ((‖p‖^2 : ℝ):ℂ)
  have sn : s≠1 := by
    intro e
    have h : ‖p‖^2=1 := Complex.ofReal_injective (show ((‖p‖^2:ℝ):ℂ)=((1:ℝ):ℂ) from e)
    exact nu (by nlinarith only [norm_nonneg p,h])
  apply (Finset.card_le_card ?_).trans (OddChordProducts.scaled_overlap hz odd sn)
  intro d hd
  obtain ⟨ho,hi⟩ := Finset.mem_inter.mp hd
  obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hi
  have oneG : (1:ℂ)∈grid q := (mem_grid pos).mpr (one_pow q)
  have factor : p-p*x=p*(1-x) := by ring
  have scaled : sqd p (p*x)=s*sqd 1 x := by
    simp only [sqd,dist_eq_norm,factor,norm_mul,mul_pow,Complex.ofReal_mul,s]
  have nonzero : sqd 1 x≠0 := by
    intro e
    exact (Finset.mem_erase.mp ho).1 (by rw [←eq,scaled,e,mul_zero])
  exact Finset.mem_inter.mpr ⟨ho,Finset.mem_image.mpr
    ⟨sqd 1 x,Finset.mem_erase.mpr ⟨nonzero,grid_label pos oneG hx⟩,scaled.symm.trans eq⟩⟩

#print axioms old_witness
#print axioms four
#print axioms normalize
#print axioms same_coset

end Erdos132.TorsionOldBanks