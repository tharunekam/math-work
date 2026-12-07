import Mathlib

namespace Erdos132.DiskBoundaryOrder

abbrev Vec := ℝ×ℝ

def dot (u v : Vec) : ℝ := u.1*v.1+u.2*v.2
def det (u v : Vec) : ℝ := u.1*v.2-u.2*v.1
def sq (u : Vec) : ℝ := dot u u

private theorem positive_sq_of_ne {u v : Vec} (different : u≠v) :
    0 < (u.1-v.1)^2+(u.2-v.2)^2 := by
  by_contra! fail
  apply different
  apply Prod.ext
  · by_contra ne
    have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    linarith [sq_nonneg (u.2-v.2)]
  · by_contra ne
    have pos := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
    linarith [sq_nonneg (u.1-v.1)]

private theorem ortho (g x : Vec) :
    (dot g x)^2+(det g x)^2=sq g*sq x := by
  dsimp [dot,det,sq]
  ring

private theorem basis_inj {g u v : Vec} (hg : 0<sq g)
    (h₁ : dot g u=dot g v) (h₂ : det g u=det g v) : u=v := by
  have hx : sq g*(u.1-v.1)=g.1*(dot g u-dot g v)-g.2*(det g u-det g v) := by
    dsimp [sq,dot,det]
    ring
  have hy : sq g*(u.2-v.2)=g.2*(dot g u-dot g v)+g.1*(det g u-det g v) := by
    dsimp [sq,dot,det]
    ring
  simp only [h₁,h₂,sub_self,mul_zero,sub_zero,add_zero] at hx hy
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hg.ne'))
    (sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hg.ne'))

def key (g x : Vec) : ℝ := det g x/dot g x

private theorem key_inj {g u v : Vec} (hg : 0<sq g) (eu : 0<dot g u)
    (ev : 0<dot g v) (ruv : sq u=sq v) (eq : key g u=key g v) : u=v := by
  have hu : det g u=key g u*dot g u := by
    unfold key
    field_simp [eu.ne']
  have hv : det g v=key g u*dot g v := by
    rw [eq]
    unfold key
    field_simp [ev.ne']
  have id := (ortho g u).trans ((congrArg (fun t : ℝ=>sq g*t) ruv).trans (ortho g v).symm)
  rw [hu,hv] at id
  have hz : ((dot g u)^2-(dot g v)^2)*(1+(key g u)^2)=0 := by
    nlinarith only [id]
  have hp : 0<1+(key g u)^2 := by positivity
  have hsq := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')
  have factor : (dot g u-dot g v)*(dot g u+dot g v)=0 := by nlinarith only [hsq]
  have hdot := sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right (add_pos eu ev).ne')
  exact basis_inj hg hdot (by rw [hu,hv,hdot])

private theorem det_pos {g u v : Vec} (hg : 0<sq g) (eu : 0<dot g u)
    (ev : 0<dot g v) (lt : key g u<key g v) : 0<det u v := by
  have h := (div_lt_div_iff₀ eu ev).mp lt
  have id : dot g u*det g v-det g u*dot g v=sq g*det u v := by
    dsimp [sq,dot,det]
    ring
  by_contra! bad
  have neg := mul_nonpos_of_nonneg_of_nonpos hg.le bad
  nlinarith only [h,id,neg]

/-- In three different directions on a circle contained in an open semicircle,
the direction between the other two strictly satisfies each positive
half-space constraint satisfied by its neighbours. -/
theorem strict_middle {g u v w q : Vec} {r t : ℝ} (hg : 0<sq g)
    (pu : 0<dot g u) (pv : 0<dot g v) (pw : 0<dot g w)
    (uv : key g u<key g v) (vw : key g v<key g w)
    (ru : sq u=r) (rv : sq v=r) (rw' : sq w=r)
    (ht : 0<t) (hu : t≤dot q u) (hw : t≤dot q w) : t<dot q v := by
  let a:=det v w
  let b:=det u v
  let c:=det u w
  have pa : 0<a := det_pos hg pv pw vw
  have pb : 0<b := det_pos hg pu pv uv
  have pc : 0<c := det_pos hg pu pw (uv.trans vw)
  have uw : u≠w := by
    intro same
    exact (uv.trans vw).ne (congrArg (key g) same)
  have gap := positive_sq_of_ne uw
  have linear (q' : Vec) : c*dot q' v=a*dot q' u+b*dot q' w := by
    dsimp [a,b,c,dot,det]
    ring
  have circle : c^2*sq v=(a+b)^2*sq u-a*b*((u.1-w.1)^2+(u.2-w.2)^2)
      +b*(a+b)*(sq w-sq u) := by
    dsimp [a,b,c,sq,dot,det]
    ring
  rw [ru,rv,rw',sub_self,mul_zero,add_zero] at circle
  have pr : 0<r := by
    have id := ortho g u
    rw [ru] at id
    by_contra! contra
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hg.le contra,sq_nonneg (det g u),sq_pos_of_pos pu]
  have tot : c<a+b := by
    by_contra! fail
    have prod := mul_nonneg (sub_nonneg.mpr fail) (show 0≤c+(a+b) by positivity)
    have bound : (a+b)^2≤c^2 := by nlinarith only [prod]
    have le := mul_le_mul_of_nonneg_right bound pr.le
    have pg := mul_pos (mul_pos pa pb) gap
    linarith
  have h := add_le_add (mul_le_mul_of_nonneg_left hu pa.le) (mul_le_mul_of_nonneg_left hw pb.le)
  have h' : c*t<c*dot q v := by
    rw [linear]
    nlinarith only [h,mul_lt_mul_of_pos_right tot ht]
  by_contra! deny
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left deny pc.le)) h'

/-- At most two different points on one circle can each be tight for a
positive half-space that contains all the points. -/
theorem tight_card (points : Finset Vec) (g : Vec) (r : ℝ) (hg : 0<sq g)
    (hemisphere : ∀x∈points,0<dot g x) (on : ∀x∈points,sq x=r)
    (tight : ∀x∈points, ∃q t, 0<t ∧ dot q x=t ∧ ∀z∈points,t≤dot q z) :
    points.card≤2 := by
  classical
  let T := points.image (key g)
  have cinj : T.card=points.card :=
    Finset.card_image_of_injOn (by
      intro x hx y hy hxy
      exact key_inj hg (hemisphere x hx) (hemisphere y hy) ((on x hx).trans (on y hy).symm) hxy)
  by_contra! three
  have ct : 2<T.card := by omega
  have nt : T.Nonempty := Finset.card_pos.mp (by omega)
  let lo := T.min' nt
  let hi := T.max' nt
  have hlo : lo∈T := T.min'_mem nt
  have hhi : hi∈T := T.max'_mem nt
  have middle : ∃v∈T,v≠lo ∧ v≠hi := by
    by_contra deny
    have sub : T ⊆ {lo,hi} := by
      intro v hv
      by_cases same : v=lo
      · simp [same]
      by_cases high : v=hi
      · simp [high]
      exact False.elim (deny ⟨v,hv,same,high⟩)
    exact (not_lt_of_ge ((Finset.card_le_card sub).trans Finset.card_le_two)) ct
  obtain ⟨k,hk,nlo,nhi⟩ := middle
  obtain ⟨x,hx,kx⟩ := Finset.mem_image.mp hlo
  obtain ⟨y,hy,ky⟩ := Finset.mem_image.mp hk
  obtain ⟨z,hz,kz⟩ := Finset.mem_image.mp hhi
  obtain ⟨q,t,ht,hyq,sat⟩ := tight y hy
  have xy : key g x<key g y := by
    rw [kx,ky]
    exact lt_of_le_of_ne (T.min'_le k hk) nlo.symm
  have yz : key g y<key g z := by
    rw [ky,kz]
    exact lt_of_le_of_ne (T.le_max' k hk) nhi
  have h := strict_middle hg (hemisphere x hx) (hemisphere y hy) (hemisphere z hz)
    xy yz (on x hx) (on y hy) (on z hz) ht (sat x hx) (sat z hz)
  exact h.ne hyq.symm

end Erdos132.DiskBoundaryOrder
#print axioms Erdos132.DiskBoundaryOrder.strict_middle
#print axioms Erdos132.DiskBoundaryOrder.tight_card
