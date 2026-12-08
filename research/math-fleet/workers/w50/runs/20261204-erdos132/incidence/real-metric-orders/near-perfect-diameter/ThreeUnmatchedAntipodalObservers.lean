import AntipodalObserverShell
import ThreeUnmatchedExtremalCore

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.NearPerfectGeometry
open OMA.S_erdos_132 (rareDistances)

def shortSquares (S : Finset Plane) (D : ℝ) : Finset ℝ :=
  ((spectrum S).erase D).image (fun c : ℝ=>c^2)

structure AntipodalCore (S T : Finset Plane) (O : Plane) (D : ℝ) (m : ℕ) : Prop where
  positive : 0<D
  subset : T⊆S
  cardinality : T.card=2*m
  short_count : ((spectrum S).erase D).card=m
  same : spectrum T=spectrum S
  circle : ∀z∈T,dist z O=D/2
  opposite : ∀z∈T,O+O-z∈T
  covered : ∀z∈T,∃q∈T,dist z q=D
  upper : ∀p∈S,∀q∈S,dist p q≤D

variable {S T : Finset Plane} {O : Plane} {D : ℝ} {m : ℕ}

theorem AntipodalCore.square_count (H : AntipodalCore S T O D m) : (shortSquares S D).card=m := by
  classical
  refine (Finset.card_image_of_injOn ?_).trans H.short_count
  intro x hx y hy e
  have xp := Erdos132.CollinearRare.realized_pos (Finset.mem_erase.mp hx).2
  have yp := Erdos132.CollinearRare.realized_pos (Finset.mem_erase.mp hy).2
  simpa only [Real.sqrt_sq xp.le,Real.sqrt_sq yp.le] using congrArg Real.sqrt e

theorem short_square_edge {A : Finset Plane} {p q : Plane} {d : ℝ} (hp : p∈A) (hq : q∈A)
    (apart : p≠q) (short : dist p q≠d) : dist p q^2∈shortSquares A d :=
  mem_image_of_mem _ (mem_erase.mpr ⟨short,mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,apart⟩,rfl⟩⟩)

theorem AntipodalCore.old_spoke (H : AntipodalCore S T O D m) {p z : Plane}
    (hp : p∈T) (zS : z∈S) (zc : dist z O=D/2) (diff : z≠p) (except : z≠O+O-p) :
    dist z p^2∈shortSquares S D := by
  apply short_square_edge zS (H.subset hp) diff
  intro e
  have opp := opposite_distance_sum z p O
  rw [e,zc,H.circle p hp] at opp
  have zero : dist z (O+O-p)^2=0 := by nlinarith only [opp]
  exact except (dist_eq_zero.mp (by simpa using zero))

theorem AntipodalCore.free_radius (H : AntipodalCore S T O D m) (many : 0<m)
    {x : Plane} (xs : x∈S) (free : ∀z∈S,dist x z≠D) (ne : x≠O) : dist x O=D/2 := by
  classical
  have out : x∉T := by
    intro h
    obtain ⟨z,hz,e⟩ := H.covered x h
    exact free z (H.subset hz) e
  let B := shortSquares S D
  have cardB : B.card=m := H.square_count
  have ranges (c : ℝ) (hc : c∈B) : 0<c ∧ c<(2*(D/2))^2 := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    obtain ⟨vD,old⟩ := mem_erase.mp hv
    obtain ⟨⟨p,q⟩,pq,e⟩ := mem_image.mp old
    obtain ⟨ps,qs,ne⟩ := mem_offDiag.mp pq
    have pos := Erdos132.CollinearRare.realized_pos old
    have lt : v<D := lt_of_le_of_ne (e ▸ H.upper p ps q qs) vD
    exact ⟨sq_pos_of_pos pos,(by rw [show 2*(D/2)=D by ring]; exact (sq_lt_sq₀ pos.le H.positive.le).mpr lt)⟩
  apply antipodal_observer_radius T O x (D/2) (by linarith [H.positive]) H.circle H.opposite B
    (card_pos.mp (by omega)) (by rw [H.cardinality,cardB]) ranges
  · intro c hc
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
    have old : v∈spectrum T := H.same.symm ▸ (mem_erase.mp hv).2
    obtain ⟨⟨p,q⟩,pq,e⟩ := mem_image.mp old
    obtain ⟨pt,qt,_⟩ := mem_offDiag.mp pq
    exact ⟨p,pt,q,qt,congrArg (fun z : ℝ=>z^2) e⟩
  · intro p hp q hq pos small
    refine short_square_edge (H.subset hp) (H.subset hq) ?_ ?_
    · rintro rfl; simp at pos
    · intro eq; rw [eq,show 2*(D/2)=D by ring] at small; exact (lt_irrefl _) small
  · exact ne
  · intro p hp
    exact short_square_edge (H.subset hp) xs (fun eq=>out (eq ▸ hp))
      (fun eq=>free p (H.subset hp) ((dist_comm _ _).trans eq))

/-- There is at most one globally diameter-free site other than the center. -/
theorem AntipodalCore.free_unique_off_center (H : AntipodalCore S T O D m) (many : 0<m)
    {x y : Plane} (xs : x∈S) (ys : y∈S) (xf : ∀z∈S,dist x z≠D) (yf : ∀z∈S,dist y z≠D)
    (xo : x≠O) (yo : y≠O) : x=y := by
  classical
  by_contra diff
  obtain ⟨p,hp⟩ := card_pos.mp (by rw [H.cardinality]; omega : 0<T.card)
  have out {v : Plane} (free : ∀z∈S,dist v z≠D) : v∉T := by
    intro member
    obtain ⟨q,hq,e⟩ := H.covered v member
    exact free q (H.subset hq) e
  have accept {v : Plane} (member : v∈S) (free : ∀z∈S,dist v z≠D) (z : Plane) (hz : z∈T) :
      dist z v^2∈shortSquares S D :=
    short_square_edge (H.subset hz) member (fun eq=>out free (eq ▸ hz))
      (fun eq=>free z (H.subset hz) ((dist_comm _ _).trans eq))
  have xc := H.free_radius many xs xf xo
  have yc := H.free_radius many ys yf yo
  have anti := two_circle_completions T O p x y (D/2) (by linarith [H.positive]) hp H.circle H.opposite
    (shortSquares S D) (by rw [H.cardinality,H.square_count])
    (fun z hz=>H.old_spoke hp (H.subset hz) (H.circle z hz))
    (out xf) (out yf) diff xc yc (accept xs xf) (accept ys yf)
  have eq := opposite_distance_sum x x O
  rw [←anti,dist_self,xc] at eq
  have sq : dist x y^2=D^2 := by nlinarith only [eq]
  apply xf y ys
  simpa only [Real.sqrt_sq (dist_nonneg x y),Real.sqrt_sq H.positive.le] using congrArg Real.sqrt sq

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.AntipodalCore.square_count
#print axioms Erdos132.NearPerfectMatching.AntipodalCore.old_spoke
#print axioms Erdos132.NearPerfectMatching.AntipodalCore.free_radius
#print axioms Erdos132.NearPerfectMatching.AntipodalCore.free_unique_off_center
