import NearPerfectGeometry
import Mathlib.Geometry.Euclidean.Sphere.Basic

noncomputable section
namespace Erdos132.NearPerfectGeometry
open Finset EuclideanGeometry
open scoped Classical BigOperators
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem coordinates (p q : Plane) : dist p q^2 = (p 0-q 0)^2+(p 1-q 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]

theorem opposite_distance_sum (x p o : Plane) :
    dist x p^2 + dist x (o+o-p)^2 = 2*(dist x o^2+dist p o^2) := by
  simp only [coordinates]
  change (x 0-p 0)^2+(x 1-p 1)^2 +
    ((x 0-(o 0+o 0-p 0))^2+(x 1-(o 1+o 1-p 1))^2) = _
  ring

/-- Actual circle intersections bound each squared-radius fiber, for any real label. -/
theorem circle_fiber_le_two (T : Finset Plane) (O V : Plane) (R d : ℝ) (ne : V ≠ O)
    (circle : ∀ x ∈ T, dist x O = R) :
    (T.filter (fun x => dist x V^2=d)).card ≤ 2 := by
  classical
  let C : Sphere Plane := ⟨O,R⟩
  let D : Sphere Plane := ⟨V,Real.sqrt d⟩
  have cd : C ≠ D := fun eq => ne (congrArg Sphere.center eq).symm
  let F := T.filter (fun x => dist x V^2=d)
  change F.card ≤ 2
  by_cases small : F.card ≤ 1
  · omega
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  have both {x : Plane} (hx : x ∈ F) : x ∈ C ∧ x ∈ D := by
    obtain ⟨xt,xd⟩ := Finset.mem_filter.mp hx
    refine ⟨circle x xt,?_⟩
    change dist x V = Real.sqrt d
    rw [← xd,Real.sqrt_sq dist_nonneg]
  apply (Finset.card_le_card (t := {p,q}) ?_).trans Finset.card_le_two
  intro y hy
  have rank : Module.finrank ℝ Plane = 2 := by simp [Plane]
  simpa only [Finset.mem_insert,Finset.mem_singleton] using
    (eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two rank cd pq
      (both hp).1 (both hq).1 (both hy).1 (both hp).2 (both hq).2 (both hy).2)

theorem circle_palette_capacity (T : Finset Plane) (O V : Plane) (R : ℝ) (hue : Finset ℝ)
    (ne : V ≠ O) (circle : ∀ x ∈ T, dist x O = R) (allowed : ∀ x ∈ T, dist x V^2 ∈ hue) :
    T.card ≤ 2*hue.card := by
  classical
  calc
    _ = ∑ c ∈ hue, (T.filter (fun x => dist x V^2=c)).card := Finset.card_eq_sum_card_fiberwise allowed
    _ ≤ ∑ _c ∈ hue, 2 := Finset.sum_le_sum (fun c _ => circle_fiber_le_two T O V R c ne circle)
    _ = _ := by simp [Nat.mul_comm]

private def longitudinal (o v p : Plane) : ℝ :=
  (v 0-o 0)*(p 0-o 0)+(v 1-o 1)*(p 1-o 1)
private def transverse (o v p : Plane) : ℝ :=
  (v 0-o 0)*(p 1-o 1)-(v 1-o 1)*(p 0-o 0)

private theorem scaled_chart (o v p q : Plane) :
    (longitudinal o v p-longitudinal o v q)^2+(transverse o v p-transverse o v q)^2 =
    dist v o^2 * dist p q^2 := by
  simp only [coordinates,longitudinal,transverse]
  ring

/-- The two neighbors give a chord of explicitly determined length without assuming that
    the site circle is a regular polygon. -/
theorem physical_two_chords (o v p q : Plane) (R d : ℝ) (rp : 0<R)
    (vc : dist v o=R) (pc : dist p o=R) (qc : dist q o=R)
    (pv : dist p v^2=d) (qv : dist q v^2=d) (distinct : p≠q) :
    (2*R)^2*dist p q^2=4*d*((2*R)^2-d) := by
  let X := longitudinal o v
  let Y := transverse o v
  have xo : X o = 0 := by simp [X,longitudinal]
  have yo : Y o = 0 := by simp [Y,transverse]
  have xv : X v = R^2 := by rw [← vc,coordinates]; dsimp [X,longitudinal]; ring
  have yv : Y v = 0 := by dsimp [Y,transverse]; ring
  have norm (a : Plane) (circle : dist a o=R) : (X a)^2+(Y a)^2=(R^2)^2 := by
    have h := scaled_chart o v a o
    change (X a-X o)^2+(Y a-Y o)^2= _ at h
    rw [xo,yo,vc,circle] at h
    simpa [pow_two] using h
  have spoke (a : Plane) (eq : dist a v^2=d) : (X a-R^2)^2+(Y a)^2=R^2*d := by
    have h := scaled_chart o v a v
    change (X a-X v)^2+(Y a-Y v)^2=_ at h
    rw [xv,yv,vc,eq] at h
    simpa using h
  have pair := scaled_chart o v p q
  change (X p-X q)^2+(Y p-Y q)^2=_ at pair
  rw [vc] at pair
  have ne : (X p,Y p) ≠ (X q,Y q) := by
    intro equal
    have xx := congrArg Prod.fst equal
    have yy := congrArg Prod.snd equal
    change X p=X q at xx
    change Y p=Y q at yy
    rw [xx,yy] at pair
    have pos := mul_pos (sq_pos_of_pos rp) (sq_pos_of_pos (dist_pos.mpr distinct))
    nlinarith only [pair,pos]
  have result := two_equal_chords (sq_pos_of_pos rp) (norm p pc) (norm q qc) (spoke p pv) (spoke q qv) ne
  rw [pair] at result
  have zero : ((2*R)^2*dist p q^2-4*d*((2*R)^2-d))*R^4 = 0 := by nlinarith only [result]
  exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (pow_ne_zero _ rp.ne'))

/-- Remove a vertex and its antipode. Every permitted squared chord occurs twice at this
    vertex if the set has 2m sites and at most m−1 remaining squared distances. -/
theorem every_chord_has_two (T : Finset Plane) (o v : Plane) (R : ℝ) (m : ℕ)
    (mpos : 0<m) (rp : 0<R) (size : T.card=2*m) (vT : v∈T) (antipode : o+o-v∈T)
    (circle : ∀ x ∈ T, dist x o=R) (hue : Finset ℝ) (hsize : hue.card=m-1)
    (allowed : ∀ x ∈ T, x≠v → x≠o+o-v → dist x v^2∈hue) :
    ∀ d ∈ hue, ∃ p ∈ T, ∃ q ∈ T, p≠q ∧ dist p v^2=d ∧ dist q v^2=d := by
  classical
  have vo : v ≠ o := fun eq => by
    have h := circle v vT
    rw [eq,dist_self] at h
    linarith
  have distinct : o+o-v ≠ v := by
    intro eq
    have vv : v+v=o+o := (sub_eq_iff_eq_add.mp eq).symm
    apply vo
    ext i
    have h := congrArg (fun p : Plane => p i) vv
    change v i+v i=o i+o i at h
    linarith
  let U := (T.erase v).erase (o+o-v)
  have hanti : o+o-v ∈ T.erase v := Finset.mem_erase.mpr ⟨distinct,antipode⟩
  have usize : U.card=2*hue.card := by
    dsimp [U]
    rw [Finset.card_erase_of_mem hanti,Finset.card_erase_of_mem vT,size,hsize]
    omega
  have sub (p : Plane) (hp : p∈U) : p∈T := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
  have adm (p : Plane) (hp : p∈U) : dist p v^2∈hue :=
    allowed p (sub p hp) (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Finset.mem_erase.mp hp).1
  have exactCount := saturated_fibers U hue (fun p => dist p v^2) adm usize
    (fun d _ => circle_fiber_le_two U o v R d vo (fun p hp => circle p (sub p hp)))
  intro d hd
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp (by
    rw [exactCount d hd]; decide : 1 < (U.filter (fun p => dist p v^2=d)).card)
  have a := Finset.mem_filter.mp hp
  have b := Finset.mem_filter.mp hq
  exact ⟨p,sub p a.1,q,sub q b.1,ne,a.2,b.2⟩

#print axioms opposite_distance_sum
#print axioms circle_fiber_le_two
#print axioms circle_palette_capacity
#print axioms physical_two_chords
#print axioms every_chord_has_two

end Erdos132.NearPerfectGeometry
