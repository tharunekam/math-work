import PrimePolygonNormalized
import ExplicitOldSpoke

namespace Erdos132.PrimePolygonSpokes
open scoped ComplexConjugate
open Erdos132.ExplicitOldSpoke
variable {p : ℕ} [hp : Fact p.Prime] {z : ℂ}

theorem product_of_distance {a b c d : ℂ} (h : dist a b=dist c d) :
    product (a-b)=product (c-d) := by
  simpa only [product,Complex.mul_conj',Complex.dist_eq] using congrArg (fun t : ℝ=>(t:ℂ)^2) h

theorem vertex_of_three (hz : IsPrimitiveRoot z p) (x : ℂ)
    (three : 2<(ExplicitOldSpoke.hits p z x).card) : ∃r<p,x=z^r := by
  classical
  have un := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hp.out.ne_zero
  have nz : z≠0 := by intro e;simp [e] at un
  have ordered (a b c : ℕ) (mA:a∈hits p z x) (mB:b∈hits p z x) (mC:c∈hits p z x)
      (ab : a<b) (bc:b<c) : ∃r<p,x=z^r := by
    obtain ⟨ha,u,hu,bu,su⟩:=Finset.mem_filter.mp mA
    obtain ⟨hb,v,hv,bv,sv⟩:=Finset.mem_filter.mp mB
    obtain ⟨hc,w,hw,bw,sw⟩:=Finset.mem_filter.mp mC
    have cp:=Finset.mem_range.mp hc
    let q:=(z^a)⁻¹*x
    have nor : ‖(z^a)⁻¹‖=1 := by simp [norm_pow,un]
    have rot (n : ℕ) (le : a≤n) : dist q (z^(n-a))=dist x (z^n) := by
      have e : z^(n-a)=(z^a)⁻¹*z^n := by
        apply mul_left_cancel₀ (pow_ne_zero a nz)
        rw [←pow_add,Nat.add_sub_of_le le,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero a nz),one_mul]
      rw [e,Complex.dist_eq,Complex.dist_eq]
      change ‖(z^a)⁻¹*x-(z^a)⁻¹*z^n‖=_
      rw [←mul_sub,norm_mul,nor,one_mul]
    have origin : dist q 1=dist 1 (z^u) := by simpa using (rot a le_rfl).trans su
    obtain ⟨r,hr,eq⟩:=normalized hz (i:=b-a) (j:=c-a) (by omega) (by omega) (by omega)
      q u v w (product_of_distance origin) (product_of_distance ((rot b ab.le).trans sv))
        (product_of_distance ((rot c (ab.trans bc).le).trans sw))
    have back : x=z^(a+r) := by
      rw [pow_add,←eq];dsimp [q];rw [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero a nz),one_mul]
    refine ⟨(a+r)%p,Nat.mod_lt _ hp.out.pos,back.trans ?_⟩
    calc
      z^(a+r)=z^((a+r)%p+p*((a+r)/p)) := by rw [Nat.mod_add_div]
      _=z^((a+r)%p) := by simp [pow_add,pow_mul,hz.pow_eq_one]
  obtain ⟨a,b,c,ma,mb,mc,ab,ac,bc⟩:=Finset.two_lt_card_iff.mp three
  rcases lt_or_gt_of_ne ab with ab|ba
  · rcases lt_or_gt_of_ne ac with ac|ca
    · rcases lt_or_gt_of_ne bc with bc|cb
      · exact ordered a b c ma mb mc ab bc
      · exact ordered a c b ma mc mb ac cb
    · exact ordered c a b mc ma mb ca ab
  · rcases lt_or_gt_of_ne ac with ac|ca
    · exact ordered b a c mb ma mc ba ac
    · rcases lt_or_gt_of_ne bc with bc|cb
      · exact ordered b c a mb mc ma bc ca
      · exact ordered c b a mc mb ma cb ba

theorem cap (hz : IsPrimitiveRoot z p) (x : ℂ) (outside : ∀r<p,x≠z^r) :
    (ExplicitOldSpoke.hits p z x).card≤2 := by
  by_contra! few
  obtain ⟨r,hr,eq⟩:=vertex_of_three hz x few
  exact outside r hr eq

theorem off_circle (hz : IsPrimitiveRoot z p) (x : ℂ) (notUnit : ‖x‖≠1) :
    (ExplicitOldSpoke.hits p z x).card≤2 := by
  apply cap hz
  intro r _ eq
  exact notUnit (by rw [eq,norm_pow,Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hp.out.ne_zero,one_pow])

theorem sharp (hz : IsPrimitiveRoot z p) (large : 5≤p) :
    let x:=1+z-z^2
    x≠0 ∧ ‖x‖≠1 ∧ (ExplicitOldSpoke.hits p z x).card=2 := by
  classical
  let x:=1+z-z^2
  change x≠0 ∧ ‖x‖≠1 ∧ _
  have un:=Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hp.out.ne_zero
  have nz : z≠0:=by intro e;simp [e] at un
  have z2 : z^2≠1:=hz.pow_ne_one_of_pos_of_lt (by decide) (by omega)
  have bar : z^2*conj x=z^2+z-1 := by
    dsimp [x];simp only [map_sub,map_add,map_one,map_pow,←Complex.inv_eq_conj un];field_simp <;> ring
  have xn : x≠0 := by
    intro e
    rw [e,map_zero,mul_zero] at bar
    apply nz
    dsimp [x] at e
    linear_combination (e-bar)/2
  have outside : ‖x‖≠1 := by
    intro norm
    have prod:=unit_product norm
    unfold product at prod
    have impossible : (1-z^2)^2=0 := by
      calc
        (1-z^2)^2=z^2-x*(z^2+z-1) := by dsimp [x];ring
        _=0 := by rw [←bar];linear_combination -z^2*prod
    exact z2 (sub_eq_zero.mp ((pow_eq_zero_iff (by decide:2≠0)).mp impossible)).symm
  have m0 : 0∈hits p z x := by
    apply member (by omega) (e:=1) (by decide) (by omega)
    simp only [pow_zero,pow_one,Complex.dist_eq]
    change ‖(1+z-z^2)-1‖=_
    rw [show (1+z-z^2)-1=z*(1-z) by ring,norm_mul,un,one_mul]
  have m1 : 1∈hits p z x := by
    apply member (by omega) (e:=2) (by decide) (by omega)
    simp only [pow_one,Complex.dist_eq]
    change ‖(1+z-z^2)-z‖=_
    rw [show (1+z-z^2)-z=1-z^2 by ring]
  have sub : ({0,1}:Finset ℕ)⊆hits p z x := by simp [m0,m1]
  have lb : 2≤(hits p z x).card := by simpa using Finset.card_le_card sub
  exact ⟨xn,outside,Nat.le_antisymm (off_circle hz x outside) lb⟩

end Erdos132.PrimePolygonSpokes
#print axioms Erdos132.PrimePolygonSpokes.vertex_of_three
#print axioms Erdos132.PrimePolygonSpokes.cap
#print axioms Erdos132.PrimePolygonSpokes.off_circle
#print axioms Erdos132.PrimePolygonSpokes.sharp
