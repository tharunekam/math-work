import TorsionOldBanks
import TorsionRepresentatives

namespace Erdos132.TorsionBankSymmetries

open OddGridAxis OddOrbitPure PhysicalOddSpokes TorsionRowsPhysical TorsionOldBanks
open scoped ComplexConjugate Classical

theorem root_conj {q : ℕ} (pos : 0<q) {x : ℂ} (hx : x∈grid q) : conj x∈grid q := by
  apply (mem_grid pos).mpr
  rw [←map_pow,(mem_grid pos).mp hx,map_one]

theorem one_mem {q : ℕ} (pos : 0<q) : (1:ℂ)∈grid q := (mem_grid pos).mpr (one_pow q)

theorem conj_squared (p v : ℂ) : sqd (conj p) (conj v)=sqd p v := by
  simp only [sqd,dist_eq_norm,←map_sub,Complex.norm_conj]

theorem swap_offsets {q : ℕ} (pos : 0<q) (p v : ℂ) :
    offsets q p v=offsets q v p := by
  apply Finset.Subset.antisymm <;> intro d hd
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    rw [symmetric]
    simpa only [mul_one] using normalize pos hx (one_mem pos) v p
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    rw [symmetric]
    simpa only [mul_one] using normalize pos hx (one_mem pos) p v

theorem conjugate_offsets {q : ℕ} (pos : 0<q) (p v : ℂ) :
    offsets q (conj p) (conj v)=offsets q p v := by
  have sub (a b : ℂ) : offsets q (conj a) (conj b)⊆offsets q a b := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    refine Finset.mem_image.mpr ⟨conj x,root_conj pos hx,?_⟩
    have h := conj_squared (conj a) (conj b*x)
    simpa only [map_mul,Complex.conj_conj] using h
  exact Finset.Subset.antisymm (sub p v) (by simpa only [Complex.conj_conj] using sub (conj p) (conj v))

theorem grid_offsets {q : ℕ} (pos : 0<q) (p : ℂ) {b : ℂ} (bg : b∈grid q) :
    offsets q p b=offsets q p 1 := by
  have bp := (mem_grid pos).mp bg
  have bn := nonzero_of_unit (unit_of_root pos.ne' bp)
  apply Finset.Subset.antisymm <;> intro d hd
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨b*x,(mem_grid pos).mpr (by rw [mul_pow,bp,(mem_grid pos).mp hx,one_mul]),
      by rw [one_mul]⟩
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
    refine Finset.mem_image.mpr ⟨x/b,(mem_grid pos).mpr (by rw [div_pow,(mem_grid pos).mp hx,bp,div_one]),?_⟩
    rw [one_mul,show b*(x/b)=x by field_simp [bn]]

noncomputable def bad (q : ℕ) (p v : ℂ) : Finset ℂ := by
  classical
  exact if ‖p‖=1 ∧ ‖v‖=1 then ∅ else exceptional q p v ∪ exceptional q p (conj v)

theorem bad_swap {q : ℕ} (pos : 0<q) (p v : ℂ) : bad q p v=bad q v p := by
  classical
  have plain := swap_offsets pos p v
  have flip : offsets q p (conj v)=offsets q v (conj p) := by
    rw [swap_offsets pos p (conj v)]
    simpa only [Complex.conj_conj] using conjugate_offsets pos v (conj p)
  by_cases both : ‖p‖=1 ∧ ‖v‖=1
  · simp [bad,both,both.2,both.1]
  · have rev : ¬(‖v‖=1 ∧ ‖p‖=1) := fun h => both ⟨h.2,h.1⟩
    simp only [bad,if_neg both,if_neg rev,exceptional,plain,flip]

theorem radius {q : ℕ} (pos : 0<q) {p x : ℂ} (h : related q p x) : ‖x‖=‖p‖ := by
  obtain ⟨z,zq,e⟩ := h
  rcases e with e|e <;> simp [e,norm_mul,unit_of_root pos.ne' zq,Complex.norm_conj]

theorem covers {q : ℕ} (pos : 0<q) {p v x y : ℂ} (rx : related q p x) (ry : related q v y)
    (nu : ¬(‖x‖=1 ∧ ‖y‖=1)) (old : sqd x y∈positiveOld q) : sqd x y∈bad q p v := by
  classical
  have nrep : ¬(‖p‖=1 ∧ ‖v‖=1) := by
    simpa only [radius pos rx,radius pos ry] using nu
  obtain ⟨a,aq,hx⟩ := rx
  obtain ⟨b,bq,hy⟩ := ry
  have ag := (mem_grid pos).mpr aq
  have bg := (mem_grid pos).mpr bq
  rw [bad,if_neg nrep]
  have left (h : sqd x y∈offsets q p v) : sqd x y∈exceptional q p v ∪ exceptional q p (conj v) :=
    Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨old,h⟩)
  have right (h : sqd x y∈offsets q p (conj v)) : sqd x y∈exceptional q p v ∪ exceptional q p (conj v) :=
    Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨old,h⟩)
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · apply left
    simpa only [hx,hy,mul_comm a p,mul_comm b v] using normalize pos ag bg p v
  · apply right
    simpa only [hx,hy,mul_comm a p,mul_comm b (conj v)] using normalize pos ag bg p (conj v)
  · apply right
    have h := normalize pos ag bg (conj p) v
    rw [←conjugate_offsets pos (conj p) v,Complex.conj_conj] at h
    simpa only [hx,hy,mul_comm a (conj p),mul_comm b v] using h
  · apply left
    have h := normalize pos ag bg (conj p) (conj v)
    rw [conjugate_offsets pos p v] at h
    simpa only [hx,hy,mul_comm a (conj p),mul_comm b (conj v)] using h

#print axioms swap_offsets
#print axioms conjugate_offsets
#print axioms grid_offsets
#print axioms bad_swap
#print axioms radius
#print axioms covers

end Erdos132.TorsionBankSymmetries