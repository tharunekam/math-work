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


/-- A concentric family of 2m paired sites and an off-center observer cannot realize
    only m globally available squared distances, for m≥5. Both palette symmetries
    and the two neighbors at the least distance are derived from the physical sites. -/
theorem outside_full_palette_impossible (T : Finset Plane) (o x : Plane) (R : ℝ) (m : ℕ)
    (many : 5 ≤ m) (rp : 0<R) (size : T.card=2*m) (outside : x ≠ o)
    (circle : ∀ p ∈ T, dist p o=R) (antipodes : ∀ p ∈ T, o+o-p∈T)
    (A : Finset ℝ) (count : A.card=m) (top : (2*R)^2∈A)
    (pos : ∀ c ∈ A, 0<c) (maximum : ∀ c ∈ A, c≤(2*R)^2)
    (chords : ∀ p ∈ T, ∀ q ∈ T, p≠q → dist p q^2∈A)
    (spokes : ∀ p ∈ T, dist p x^2∈A) : False := by
  classical
  let L := (2*R)^2
  let K := 2*(dist x o^2+R^2)
  let B := A.erase L
  have bsize : B.card=m-1 := by dsimp [B]; rw [Finset.card_erase_of_mem top,count]
  have nonempty : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v,vt⟩ := nonempty
  have allowed {p : Plane} (pt : p∈T) (pv : p≠v) (pa : p≠o+o-v) : dist p v^2∈B := by
    refine Finset.mem_erase.mpr ⟨?_,chords p pt v vt pv⟩
    intro eq
    have h := opposite_distance_sum p v o
    rw [circle p pt,circle v vt] at h
    change dist p v^2=(2*R)^2 at eq
    have z : dist p (o+o-v)^2=0 := by nlinarith only [eq,h]
    exact pa (dist_eq_zero.mp (by simpa using z))
  have two := every_chord_has_two T o v R m (by omega) rp size vt (antipodes v vt) circle B bsize
    (fun _ pt pv pa => allowed pt pv pa)
  have spokeCount := saturated_fibers T A (fun p => dist p x^2) spokes
    (by rw [count]; exact size) (fun d _ => circle_fiber_le_two T o x R d outside circle)
  have full (d : ℝ) (hd : d∈A) : K-d∈A := by
    have existsSite : (T.filter (fun p => dist p x^2=d)).Nonempty := Finset.card_pos.mp (by
      rw [spokeCount d hd]; decide)
    obtain ⟨p,hp⟩ := existsSite
    obtain ⟨pt,hit⟩ := Finset.mem_filter.mp hp
    have h := opposite_distance_sum x p o
    rw [dist_comm x p,hit,circle p pt,dist_comm x (o+o-p)] at h
    have eq : K-d=dist (o+o-p) x^2 := by dsimp [K]; linarith only [h]
    rw [eq]; exact spokes _ (antipodes p pt)
  have short (d : ℝ) (hd : d∈A) (small : d<L) : L-d∈A := by
    obtain ⟨p,pt,q,qt,ne,hit,_⟩ := two d (Finset.mem_erase.mpr ⟨small.ne,hd⟩)
    have h := opposite_distance_sum v p o
    rw [dist_comm v p,hit,circle v vt,circle p pt,dist_comm v (o+o-p)] at h
    have eq : L-d=dist (o+o-p) v^2 := by dsimp [L]; nlinarith only [h]
    have separate : o+o-p≠v := by
      intro e
      rw [e,dist_self] at eq
      nlinarith only [eq,small]
    rw [eq]
    exact chords _ (antipodes p pt) v vt separate
  obtain ⟨d,dp,Ld,form⟩ := reflected_progression A L K top pos maximum full short
  have dmem : d ∈ A := by
    rw [form]
    apply Finset.mem_image.mpr
    exact ⟨0,Finset.mem_range.mpr (by omega),by simp⟩
  have high : (1:ℝ)<m := by exact_mod_cast (show 1<m by omega)
  have small : d<L := by
    rw [Ld,count]
    nlinarith only [mul_pos (sub_pos.mpr high) dp]
  obtain ⟨p,pt,q,qt,ne,pv,qv⟩ := two d (Finset.mem_erase.mpr ⟨small.ne,dmem⟩)
  have chord := physical_two_chords o v p q R d rp (circle v vt) (circle p pt) (circle q qt) pv qv ne
  have hue := chords p pt q qt ne
  rw [form] at hue
  obtain ⟨j,_,val⟩ := Finset.mem_image.mp hue
  apply two_neighbors_contradiction (m := m) (j := j+1) (D := L) (d := d)
    (s := dist p q^2) many dp
  · simpa only [count] using Ld
  · simpa only [Nat.cast_succ] using val.symm
  · exact chord

#print axioms outside_full_palette_impossible
#print axioms opposite_distance_sum
#print axioms circle_fiber_le_two
#print axioms circle_palette_capacity
#print axioms physical_two_chords
#print axioms every_chord_has_two

end Erdos132.NearPerfectGeometry
