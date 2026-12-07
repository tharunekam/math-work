import FieldSpokePlaneWord

namespace Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FourCoefficient
open Erdos132.PlanarGram (Plane)

structure Chart (r : Model) (s t : ℝ) (x : Nat → Plane) : Prop where
  nonzero : s≠0
  root : equation r.m t=0
  irreducible : Irreducible (modulusPoly r.m)
  realizes : Realizes r s t x
  coefficients : ∀ v∈r.palette, Closed r.m v
  groupNumerators : ∀ g∈r.groups, Closed r.m g.numerator
  checked : r.check=true

structure Exterior (r : Model) (s t D : ℝ) (x : Nat → Plane) (p : Plane) : Prop where
  disjoint : ∀ i<r.n, length s p (x i)≠0
  fresh : D∉r.palette.map (fun v => eval v t)
  hit : ∃ i<r.n, length s p (x i)=D
  allowed : ∀ i<r.n, length s p (x i)∈r.palette.map (fun v => eval v t) ∨ length s p (x i)=D

abbrev InMeasuredGroup (r : Model) (s t D : ℝ) (x : Nat → Plane) (p : Plane) : Prop :=
  ∃ g∈r.groups, physicalWord r s t x p∈g.words ∧ eval g.numerator t=D*eval g.denominator t

theorem recognized_trial {r : Model} {s t D : ℝ} {x : Nat → Plane} {p : Plane}
    (chart : Chart r s t x) (site : Exterior r s t D x p)
    {a b c : Nat} (ha : a<r.n) (hb : b<r.n) (hc : c<r.n)
    (noncol : determinant (x a) (x b) (x c)≠0)
    {u v : V} (hu : Represents r.m t u (projection s (x a) (x b) p))
    (hv : Represents r.m t v (projection s (x a) (x c) p))
    (old : Option Nat)
    (guard : old.any (fun i => decide (radiusNumerator r (frame r a b c) u v≠
      (frame r a b c).radii.getD i zero))=false)
    (accepted : accepts r (frame r a b c).G (classify r (frame r a b c) u v old)=true) :
    InMeasuredGroup r s t D x p := by
  let f := frame r a b c
  let ys := numerators r f u v (radiusNumerator r f u v)
  obtain ⟨z,hz,e,kind⟩ := identify_actual p chart.root chart.irreducible chart.realizes
    chart.coefficients ha hb hc chart.nonzero noncol hu hv site.disjoint site.fresh site.hit site.allowed
  have word := word_of_actual p chart.root chart.irreducible chart.realizes
    chart.coefficients ha hb hc chart.nonzero noncol hu hv
  have classified : classify r f u v old=.star (physicalWord r s t x p) z := by
    simp only [classify,f,guard,Bool.false_eq_true,↓reduceIte,kind,word]
  change accepts r f.G (classify r f u v old)=true at accepted
  rw [classified] at accepted
  have rows := all_actual_rows p chart.root chart.realizes ha hb hc hu hv
  have hG := (represents_frame chart.root chart.realizes ha hb hc).2.2.2
  apply measured_group chart.root accepted (rows.1 z hz) chart.groupNumerators
  · simpa only [hG.2] using e
  · simpa only [hG.2] using gram_ne_zero chart.nonzero noncol

theorem recognized_centre {r : Model} {s t D : ℝ} {x : Nat → Plane} {p : Plane}
    (chart : Chart r s t x) (site : Exterior r s t D x p)
    {a b c : Nat} (ab : a<b) (bc : b<c) (cn : c<r.n)
    (noncol : determinant (x a) (x b) (x c)≠0)
    (equal_b : length s (x a) p=length s (x b) p)
    (equal_c : length s (x a) p=length s (x c) p) : InMeasuredGroup r s t D x p := by
  have an : a<r.n := by omega
  have bn : b<r.n := by omega
  obtain ⟨hA,hC,_,hG⟩ := represents_frame chart.root chart.realizes an bn cn
  have nz : (frame r a b c).G≠zero := by
    intro eq
    have bad := hG.2
    rw [eq] at bad
    exact gram_ne_zero chart.nonzero noncol (by simpa [zero,constant,eval] using bad.symm)
  obtain ⟨u,v⟩ := centre_projections equal_b equal_c
  exact recognized_trial chart site an bn cn noncol (hA.congr u.symm) (hC.congr v.symm)
    none rfl (accepted_trials chart.checked ab bc cn nz).1

end Erdos132.FieldSpoke.PlaneFrame

#print axioms Erdos132.FieldSpoke.PlaneFrame.recognized_trial
#print axioms Erdos132.FieldSpoke.PlaneFrame.recognized_centre
