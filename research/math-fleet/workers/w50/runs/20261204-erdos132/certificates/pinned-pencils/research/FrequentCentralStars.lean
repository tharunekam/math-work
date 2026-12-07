import CentralStars

namespace PinnedPencils.CentralStars

open Finset OMA.S_erdos_132
open scoped Classical

/-- A diameter length of a finite planar set occurs on at most one unordered edge per site. -/
theorem diameter_count_le {A : Finset Site} {a b : Site} (ne : a≠b)
    (bound : ∀ x∈A, ∀ y∈A, dist x y ≤ dist a b) :
    pairMultiplicity A (dist a b) ≤ A.card := by
  classical
  have none : ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d => dist a b<d)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨src,larger⟩ := mem_filter.mp hd
    obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp src
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp xy
    exact (not_lt_of_ge (bound x hx y hy)) larger
  have rank : ((A.offDiag.image (fun p => dist p.1 p.2)).filter (fun d => dist a b<d)).card ≤ 0 := by
    simp [none]
  simpa using OMA.R_erdos_132_R2.pairMultiplicity_le_of_upper_rank A (dist_pos.mpr ne) rank

/-- Two frequent lengths never use the diameter edge itself. -/
theorem two_frequent_diameter_budget (A : Finset Site) {a b : Site} (ha : a∈A) (hb : b∈A)
    (ne : a≠b) (bound : ∀ x∈A, ∀ y∈A, dist x y ≤ dist a b)
    {e f : ℝ} (ef : e≠f) (pe : A.card < pairMultiplicity A e)
    (pf : A.card < pairMultiplicity A f) :
    pairMultiplicity A e + pairMultiplicity A f ≤
    pairMultiplicity (rest A a b) e + pairMultiplicity (rest A a b) f + A.card + 6 := by
  classical
  have cap := diameter_count_le ne bound
  have missing : dist b a ∉ ({e,f} : Finset ℝ) := by
    rw [dist_comm b a]
    intro hit
    rcases mem_insert.mp hit with he|hf
    · rw [←he] at pe
      exact (not_lt_of_ge cap) pe
    · have eq := mem_singleton.mp hf
      rw [←eq] at pf
      exact (not_lt_of_ge cap) pf
  have stars := incident_le_of_absent A ha hb ne ({e,f} : Finset ℝ) missing
  have sz : ({e,f} : Finset ℝ).card=2 := by simp [ef]
  rw [sz] at stars
  have total := erase_pins_exact A ha hb ne ({e,f} : Finset ℝ)
  have different : e ∉ ({f} : Finset ℝ) := by simpa using ef
  simp only [sum_insert different,sum_singleton] at total
  omega

/-- At least n−4 edges of the two frequent lengths avoid both diameter pins. -/
theorem frequent_inside_two_pins (A : Finset Site) {a b : Site} (ha : a∈A) (hb : b∈A)
    (ne : a≠b) (bound : ∀ x∈A, ∀ y∈A, dist x y ≤ dist a b)
    {e f : ℝ} (ef : e≠f) (pe : A.card < pairMultiplicity A e)
    (pf : A.card < pairMultiplicity A f) :
    A.card ≤ pairMultiplicity (rest A a b) e + pairMultiplicity (rest A a b) f + 4 := by
  have pair := two_frequent_diameter_budget A ha hb ne bound ef pe pf
  omega

end PinnedPencils.CentralStars
#print axioms PinnedPencils.CentralStars.diameter_count_le
#print axioms PinnedPencils.CentralStars.two_frequent_diameter_budget
#print axioms PinnedPencils.CentralStars.frequent_inside_two_pins
