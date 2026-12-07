import ThreePrimeTriangleFirst

namespace Erdos132.ThreePrimeBalance
open Erdos132.ThirtyStarSieve

private theorem positive_wedge {A : ℂ} (root : A^30=1) (br : (1/2:ℝ)<A.re) (up : 0<A.im) :
    ∃ i : Fin 4, A=standard^(i.val+1) := by
  have non : A≠1 := by intro e; simp [e] at up
  obtain ⟨j,mem,pow,side⟩ := signed_chart root br non
  have pos := side.mpr up
  have bound : j≤4 := by
    simp only [signed,List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  let i : Fin 4 := ⟨j.toNat-1,by omega⟩
  refine ⟨i,?_⟩
  have ii : (((i.val+1:ℕ):ℤ))=j := by dsimp [i]; omega
  rw [←zpow_natCast,ii,pow]

theorem red_six {R K : Type*} [CommRing R] [Field K] (emb : R →+* ℂ)
    (inj : Function.Injective emb) (red : R →+* K) (three : (3:K)=0)
    (s : Rˣ) (six : IsPrimitiveRoot (emb (s:R)) 6) : red (s:R) = -1 := by
  have f : (s:R)^2-(s:R)+1=0 := by
    apply inj
    simpa only [map_pow,map_sub,map_add,map_one,map_zero] using ThreePrimeLastOrder.sixth_quadratic six
  have r := congrArg red f
  simp only [map_pow,map_sub,map_add,map_one,map_zero] at r
  have square : (red (s:R)+1)^2=0 := by linear_combination r+(red (s:R))*three
  have zero : red (s:R)+1=0 := by by_contra ne; exact (pow_ne_zero 2 ne) square
  linear_combination zero

private theorem mirror_or_root {R : Type*} [CommRing R]
    (emb : R →+* ℂ) {n : ℕ} (hn : 0<n) (en : Even n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (a q : Rˣ) (h : strictPure emb n a q) :
    (emb (a:R))*(emb (q:R))=1 ∨ (emb (a:R))^30=1 := by
  obtain ⟨eta,atn,qt,et,ar,qr,a1,q1,len,eq⟩ := h
  exact (SectorStar.mirror_or_thirtieth hn en hz (emb (a:R)) (emb (q:R)) eta atn qt et
    ar qr a1 q1 len eq).imp_right And.left

theorem mapped_inv {R L : Type*} [CommRing R] [Field L] (f : R →+* L) (u : Rˣ) :
    f ((u⁻¹:Rˣ):R)=1/f (u:R) := by
  let m := Units.map f.toMonoidHom
  change ((m (u⁻¹):Lˣ):L)=1/((m u:Lˣ):L)
  rw [map_inv,Units.val_inv_eq_inv_val,one_div]

theorem mapped_div {R L : Type*} [CommRing R] [Field L] (f : R →+* L) (u v : Rˣ) :
    f ((u/v:Rˣ):R)=f (u:R)/f (v:R) := by
  let m := Units.map f.toMonoidHom
  change ((m (u/v):Lˣ):L)=((m u:Lˣ):L)/((m v:Lˣ):L)
  rw [map_div,Units.val_div_eq_div_val]

theorem first_ray {R K : Type*} [CommRing R] [Field K]
    (emb : R →+* ℂ) (inj : Function.Injective emb) (red : R →+* K) (three : (3:K)=0)
    {n : ℕ} (hn : 0<n) (en : Even n) {z : ℂ} (hz : IsPrimitiveRoot z n)
    (a s q : Rˣ) (ss : emb (s:R)=standard^5) (six : IsPrimitiveRoot (emb (s:R)) 6)
    (br : (1/2:ℝ)<(emb (a:R)).re) (up : 0<(emb (a:R)).im) (nontrivial : red (q:R)≠1)
    (left : strictPure emb n a⁻¹ q ∨ 1-red (q:R)=red ((a⁻¹:Rˣ):R))
    (right : strictPure emb n (s/a) q ∨ 1-red (q:R)=red ((s/a:Rˣ):R)) :
    (q=a ∨ q=a/s) ∧ (red (q:R))^2=red (q:R)+1 := by
  let F := Units.map emb.toMonoidHom
  let G := Units.map red.toMonoidHom
  have az : emb (a:R)≠0 := (F a).ne_zero
  have rz : red (a:R)≠0 := (G a).ne_zero
  have sz : red (s:R)≠0 := (G s).ne_zero
  have na : (emb (a:R))^30≠1 := by
    intro e
    obtain ⟨i,ai⟩ := positive_wedge e br up
    exact no_integral_triangle_grid emb inj red three hn en hz a s ss i ai
      ⟨q,nontrivial,left,right⟩
  have mulEq (u v : Rˣ) (m : emb (u:R)*emb (v:R)=1) : u*v=1 := by
    apply Units.ext
    apply inj
    simpa only [Units.val_mul,Units.val_one,map_mul,map_one] using m
  have lm : q=a ∨ 1-red (q:R)=1/red (a:R) := by
    rcases left with h|h
    · rcases mirror_or_root emb hn en hz a⁻¹ q h with m|rt
      · left
        have e := mulEq _ _ m
        simpa [mul_assoc] using congrArg (fun x : Rˣ => a*x) e
      · rw [mapped_inv,div_pow,one_pow] at rt
        have p := (div_eq_iff (pow_ne_zero 30 az)).mp rt
        exact False.elim (na (by simpa using p.symm))
    · exact .inr ((mapped_inv red a) ▸ h)
  have rm : q=a/s ∨ 1-red (q:R)=red (s:R)/red (a:R) := by
    rcases right with h|h
    · rcases mirror_or_root emb hn en hz (s/a) q h with m|rt
      · left
        have e := mulEq _ _ m
        have eq := congrArg (fun x : Rˣ => x*(a/s)) e
        simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using eq
      · have sn : (emb (s:R))^30=1 := by rw [show (30:ℕ)=6*5 by decide,pow_mul,six.pow_eq_one,one_pow]
        rw [mapped_div,div_pow,sn] at rt
        have p := (div_eq_iff (pow_ne_zero 30 az)).mp rt
        exact False.elim (na (by simpa using p.symm))
    · exact .inr ((mapped_div red s a) ▸ h)
  have sr := red_six emb inj red three s six
  have sep : red (s:R)≠1 := by
    intro eq
    apply (one_ne_zero : (1:K)≠0)
    linear_combination three+eq-sr
  rcases lm with l|l <;> rcases rm with m|m
  · have same : a=a/s := l.symm.trans m
    have e := congrArg (fun v : Rˣ => red (v:R)) same
    rw [mapped_div] at e
    have prod := (eq_div_iff sz).mp e
    exact False.elim (sep (mul_left_cancel₀ rz (by simpa only [mul_one] using prod)))
  · refine ⟨.inl l,?_⟩
    rw [l] at m ⊢
    have t := (eq_div_iff rz).mp m
    linear_combination -t-sr
  · refine ⟨.inr m,?_⟩
    have ratio : red (q:R)*red (s:R)=red (a:R) := by
      have e := congrArg (fun v : Rˣ => red (v:R)) m
      rw [mapped_div] at e
      exact (eq_div_iff sz).mp e
    have zero := (eq_div_iff rz).mp l
    rw [←ratio,sr] at zero
    linear_combination zero
  · have e := (div_eq_div_iff rz rz).mp (l.symm.trans m)
    exact False.elim (sep (mul_right_cancel₀ rz (by simpa only [one_mul] using e.symm)))

/-- At most one of the two permitted first mirrors can occur at a ray.
Their reduced labels are opposite, and cannot satisfy the same quadratic. -/
theorem unique_first {R K : Type*} [CommRing R] [Field K] (red : R →+* K) (three : (3:K)=0)
    (a s u v : Rˣ) (sign : red (s:R)= -1)
    (hu : u=a ∨ u=a/s) (hv : v=a ∨ v=a/s)
    (ug : (red (u:R))^2=red (u:R)+1) (vg : (red (v:R))^2=red (v:R)+1) : u=v := by
  have incompatible (x y : Rˣ) (first : x=a) (next : y=a/s)
      (xg : (red (x:R))^2=red (x:R)+1) (yg : (red (y:R))^2=red (y:R)+1) : False := by
    rw [first] at xg
    rw [next,mapped_div,sign,div_neg,div_one] at yg
    have unit : red (a:R)≠0 := (Units.map red.toMonoidHom a).ne_zero
    apply unit
    linear_combination (red (a:R))*three+xg-yg
  rcases hu with h|h <;> rcases hv with k|k
  · exact h.trans k.symm
  · exact False.elim (incompatible u v h k ug vg)
  · exact False.elim (incompatible v u k h vg ug)
  · exact h.trans k.symm

end Erdos132.ThreePrimeBalance

#print axioms Erdos132.ThreePrimeBalance.first_ray
#print axioms Erdos132.ThreePrimeBalance.unique_first
