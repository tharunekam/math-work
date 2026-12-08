import AllDiameter
import ThreeSpokeDiameterCell

namespace Erdos132.ThreeSpokeBatch
open Erdos132.PlanarGram OMA.S_erdos_132 Finset

theorem normalized_diameter_rare (A : Finset Plane) {c : ℝ} (pc : 0<c)
    (bound : ∀x∈A,∀y∈A,c^2*sqDist x y≤3) {a b : Plane}
    (ha : a∈A) (hb : b∈A) (ab : a≠b) (diam : c^2*sqDist a b=3) :
    Real.sqrt 3/c∈rareDistances A := by
  classical
  let D := Real.sqrt 3/c
  have pos : 0<D := div_pos (Real.sqrt_pos.mpr (by norm_num)) pc
  have eq : dist a b=D := by
    change dist a b=Real.sqrt 3/c
    rw [←diam,show c^2*sqDist a b=(c*dist a b)^2 by rw [sqDist,mul_pow],
      Real.sqrt_sq (mul_nonneg pc.le dist_nonneg)]
    field_simp [pc.ne']
  have hd : D∈A.offDiag.image (fun e=>dist e.1 e.2) :=
    mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,ab⟩,eq⟩
  have sqr : c^2*D^2=3 := ThreeSpokeRarity.normalized_square pc (by norm_num)
  have upper : ∀x∈A,∀y∈A,dist x y≤D := by
    intro x hx y hy
    apply (sq_le_sq₀ dist_nonneg pos.le).mp
    have h := bound x hx y hy
    change c^2*(dist x y)^2≤3 at h
    by_contra! large
    have forced := mul_pos (sq_pos_of_pos pc) (sub_pos.mpr large)
    nlinarith only [forced,h,sqr]
  exact mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,
    Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A D pos upper)⟩

theorem two_rare_from_cross {A : Finset Plane} {c : ℝ} (pc : 0<c)
    (diam : Real.sqrt 3/c∈rareDistances A) {z : ℝ} (below : z<1)
    (rz : Real.sqrt z/c∈rareDistances A) : 2≤(rareDistances A).card := by
  have strict : Real.sqrt z < Real.sqrt 3 :=
    (Real.sqrt_le_sqrt below.le).trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  exact one_lt_card.mpr ⟨_,rz,_,diam,(div_lt_div_of_pos_right strict pc).ne⟩

theorem two_rare_of_four_cell {ι : Type*} (A S : Finset Plane) (sub : S⊆A)
    (region : Plane→ι) (g : Plane→Fin 4) (c : ℝ) (pc : 0<c)
    (bound : ∀x∈A,∀y∈A,c^2*sqDist x y≤3) {a b : Plane}
    (ha : a∈A) (hb : b∈A) (ab : a≠b) (diam : c^2*sqDist a b=3) (outa : a∉S) (outb : b∉S)
    (many : 9≤S.card) (small : ∀k,(S.filter (fun x=>g x=k)).card≤3)
    (occ : ∀k,∃x∈S,g x=k) {l m u : ℝ} (lm : l<m) (mu : m<u)
    (inside : ∀x∈S,∀y∈S,x≠y→g x=g y→c^2*sqDist x y=1 ∨ c^2*sqDist x y=3)
    (outside : ∀x∈S,∀y∈S,g x≠g y→c^2*sqDist x y∈([l,m,u]:List ℝ))
    (same : ∀x∈A,∀y∈A,c^2*sqDist x y∈([l,m,u]:List ℝ)→region x=region y)
    (within : ∀x∈A,∀y∈A,x≠y→region x=region y→c^2*sqDist x y∈([1,3,l,m,u]:List ℝ))
    (attained : ∀z∈([l,m,u]:List ℝ),∃x∈A,∃y∈A,x≠y ∧ c^2*sqDist x y=z) :
    2≤(rareDistances A).card := by
  obtain ⟨z,_,below,rz⟩ := actual_four_cell_diameter A S sub region g c pc bound ha hb ab diam
    outa outb many small occ lm mu inside outside same within attained
  exact two_rare_from_cross pc (normalized_diameter_rare A pc bound ha hb ab diam) below rz

#print axioms normalized_diameter_rare
#print axioms two_rare_from_cross
#print axioms two_rare_of_four_cell
end Erdos132.ThreeSpokeBatch
