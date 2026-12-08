import TwoRadiusDiameterObservers
import HullDiameterIncidence

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open Erdos132.TwoRadiusDiameterObservers (Plane diameter_spokes_injective)
open scoped Classical BigOperators

/-- Euler's quadrilateral identity compares the four ordinary cross distances
with the displacement of the two doubled midpoints. -/
theorem four_cross_energy (x y P Q : Plane) :
    dist x P^2+dist x Q^2+dist y P^2+dist y Q^2 =
      dist x y^2+dist P Q^2+dist (x+y) (P+Q)^2 := by
  simp only [DiameterArc.dist_sq_coords]
  change _ = _+(((x 0+y 0)-(P 0+Q 0))^2+((x 1+y 1)-(P 1+Q 1))^2)
  ring

/-- A margin with k distinct readings from a palette of size k+1 has a
single omitted value, with the same identity for the sum of squares. -/
theorem one_missing_square_sum {k : ℕ} (B : Finset ℝ) (size : B.card=k+1)
    (f : Fin k→ℝ) (inj : Function.Injective f) (inside : ∀i,f i∈B) :
    ∃c∈B,c∉univ.image f ∧ (∑ i,(f i)^2)+c^2=∑x∈B,x^2 := by
  classical
  let I := univ.image f
  have sub : I⊆B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact inside i
  have cardI : I.card=k := by simp [I,card_image_of_injective _ inj]
  have positive : 0<(B\I).card := by rw [card_sdiff_of_subset sub,size,cardI] <;> omega
  obtain ⟨c,hc⟩ := card_pos.mp positive
  obtain ⟨cB,cI⟩ := mem_sdiff.mp hc
  have eq : I=B.erase c := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_erase.mpr ⟨fun h=>cI (h ▸ hx),sub hx⟩
    · rw [card_erase_of_mem cB,size,cardI] <;> omega
  have total := sum_erase_add B (fun x : ℝ=>x^2) cB
  rw [←eq] at total
  change (∑ x∈univ.image f,x^2)+c^2=∑x∈B,x^2 at total
  rw [sum_image inj.injOn] at total
  exact ⟨c,cB,cI,total⟩

/-- Four omitted squared lengths account exactly for the total squared
displacement of the matching midpoints from a fixed diameter midpoint.
The palette consists of ordinary Euclidean distances. -/
theorem diameter_star_energy {k : ℕ} (S : Finset Plane) (P Q : Plane)
    (hp : P∈S) (hq : Q∈S) (ne : P≠Q) (cap : ∀p∈S,∀q∈S,dist p q≤dist P Q)
    (a : (Fin k × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pins : ∀t,a t≠P ∧ a t≠Q) (edge : ∀i,dist (a (i,false)) (a (i,true))=dist P Q)
    (B : Finset ℝ) (size : B.card=k+1) (allowed : ∀t,dist (a t) P∈B ∧ dist (a t) Q∈B) :
    ∃e₁∈B,∃e₂∈B,∃e₃∈B,∃e₄∈B,
      (∑i,dist (a (i,false)+a (i,true)) (P+Q)^2) +
        2*(k:ℝ)*dist P Q^2+e₁^2+e₂^2+e₃^2+e₄^2=4*(∑c∈B,c^2) := by
  classical
  obtain ⟨b,uP,uQ,lP,lQ⟩ := diameter_spokes_injective S P Q hp hq ne cap a inside pins edge
  obtain ⟨e₁,h₁,_,s₁⟩ := one_missing_square_sum B size _ uP (fun i=>(allowed (i,b i)).1)
  obtain ⟨e₂,h₂,_,s₂⟩ := one_missing_square_sum B size _ uQ (fun i=>(allowed (i,b i)).2)
  obtain ⟨e₃,h₃,_,s₃⟩ := one_missing_square_sum B size _ lP (fun i=>(allowed (i,!(b i))).1)
  obtain ⟨e₄,h₄,_,s₄⟩ := one_missing_square_sum B size _ lQ (fun i=>(allowed (i,!(b i))).2)
  have row (i : Fin k) :
      dist (a (i,b i)) P^2+dist (a (i,b i)) Q^2+
        dist (a (i,!(b i))) P^2+dist (a (i,!(b i))) Q^2 =
        2*dist P Q^2+dist (a (i,false)+a (i,true)) (P+Q)^2 := by
    have h := four_cross_energy (a (i,false)) (a (i,true)) P Q
    rw [edge i] at h
    cases hb : b i <;> simp only [Bool.not_true,Bool.not_false] <;> linarith only [h]
  have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>row i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
  refine ⟨e₁,h₁,e₂,h₂,e₃,h₃,e₄,h₄,?_⟩
  linarith only [s₁,s₂,s₃,s₄,total]

/-- If even the k largest squared lengths average at most half a squared
diameter, all k actual diameter midpoints coincide with the distinguished one. -/
theorem midpoint_of_short_average {k : ℕ} (S : Finset Plane) (P Q : Plane)
    (hp : P∈S) (hq : Q∈S) (ne : P≠Q) (cap : ∀p∈S,∀q∈S,dist p q≤dist P Q)
    (a : (Fin k × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pins : ∀t,a t≠P ∧ a t≠Q) (edge : ∀i,dist (a (i,false)) (a (i,true))=dist P Q)
    (B : Finset ℝ) (size : B.card=k+1) (allowed : ∀t,dist (a t) P∈B ∧ dist (a t) Q∈B)
    (r : ℝ) (smallest : ∀c∈B,r^2≤c^2) (mean : 2*((∑c∈B,c^2)-r^2)≤(k:ℝ)*dist P Q^2) :
    ∀i,a (i,false)+a (i,true)=P+Q := by
  classical
  obtain ⟨u,hu,v,hv,w,hw,z,hz,total⟩ := diameter_star_energy S P Q hp hq ne cap a inside pins edge B size allowed
  intro i
  have term := Finset.single_le_sum
    (f:=fun j : Fin k=>dist (a (j,false)+a (j,true)) (P+Q)^2)
    (fun j (_ : j∈Finset.univ)=>sq_nonneg _) (Finset.mem_univ i)
  have zero : dist (a (i,false)+a (i,true)) (P+Q)^2=0 := by
    linarith only [term,total,mean,smallest u hu,smallest v hv,smallest w hw,smallest z hz,
      sq_nonneg (dist (a (i,false)+a (i,true)) (P+Q))]
  exact dist_eq_zero.mp (by simpa using zero)

end Erdos132.NearPerfectMatching

#print axioms Erdos132.NearPerfectMatching.four_cross_energy
#print axioms Erdos132.NearPerfectMatching.one_missing_square_sum
#print axioms Erdos132.NearPerfectMatching.diameter_star_energy
#print axioms Erdos132.NearPerfectMatching.midpoint_of_short_average
