import DiameterObserverSimilarity

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open Erdos132.ScarceColourCover (Plane)
open Erdos132.RegularRootParameters (direction powerRoots)
open scoped Classical

private def complexPoint (p : Plane) : ℂ := ⟨p 0,p 1⟩
private def spin (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)
private def phaseGenerator (n : ℕ) : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/(n:ℂ))
private def normalizePoint (O : Plane) (a g : ℂ) (p : Plane) : ℂ :=
  (complexPoint p-complexPoint O)/a*g

private theorem point_dist (p q : Plane) : dist (complexPoint p) (complexPoint q)=dist p q := by
  have sq : dist (complexPoint p) (complexPoint q)^2=dist p q^2 := by
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,E51.ec_dist_sq]
    simp only [Complex.sub_re,Complex.sub_im,complexPoint]
    ring
  have h := congrArg Real.sqrt sq
  simpa only [Real.sqrt_sq (dist_nonneg : 0≤dist (complexPoint p) (complexPoint q)),
    Real.sqrt_sq (dist_nonneg : 0≤dist p q)] using h

private theorem spin_add (t u : ℝ) : spin (t+u)=spin t*spin u := by
  unfold spin
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem generator_power (n j : ℕ) :
    phaseGenerator n^j = spin (2*Real.pi*(j:ℝ)/n) := by
  unfold phaseGenerator spin
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem generator_norm (n : ℕ) : ‖phaseGenerator n‖=1 := by
  have eq : phaseGenerator n=spin (2*Real.pi/n) := by
    simpa only [pow_one,Nat.cast_one,mul_one] using generator_power n 1
  rw [eq]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem normalize_dist (O : Plane) (a g : ℂ) (unit : ‖g‖=1) (x y : Plane) :
    dist (normalizePoint O a g x) (normalizePoint O a g y)=‖a‖⁻¹*dist x y := by
  have delta : normalizePoint O a g x-normalizePoint O a g y=(complexPoint x-complexPoint y)/a*g := by
    unfold normalizePoint
    ring
  rw [dist_eq_norm,delta,norm_mul,norm_div,unit,mul_one,←dist_eq_norm,point_dist,div_eq_mul_inv,mul_comm]

private def normalizeEmbedding (O : Plane) (a g : ℂ) (ha : a≠0) (unit : ‖g‖=1) : Plane ↪ ℂ where
  toFun := normalizePoint O a g
  inj' := by
    intro x y eq
    have vanish : ‖a‖⁻¹*dist x y=0 := by rw [←normalize_dist O a g unit,eq,dist_self]
    exact dist_eq_zero.mp ((mul_eq_zero.mp vanish).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr ha)))

/-- A Fishburn coordinate arc gives one common complex similarity. Rotating by
one angular step sends its omitted last vertex to the identity, so the same chart
works for a whole even polygon and for a punctured odd polygon. -/
theorem physical_regular_chart {n m : ℕ} (many : 0<m) (T : Finset Plane) (size : T.card=2*m)
    (arc : E51.IsRegularArc n (2*m) T) (side : n=2*m ∨ n=2*m+1) :
    ∃ (O : Plane) (f : Plane ↪ ℂ) (r : ℝ), 0<r ∧ (∀x y,dist (f x) (f y)=r*dist x y) ∧
      f O=0 ∧ (∀x∈T, ‖f x‖=1) ∧
      ((n=2*m ∧ ∀z:ℂ,z∈T.map f ↔ z^n=1) ∨
       (n=2*m+1 ∧ ∀z:ℂ,z∈T.map f ↔ z^n=1 ∧ z≠1)) := by
  classical
  obtain ⟨O,R,θ,rpos,coords⟩ := arc
  let a : ℂ := (R:ℂ)*spin θ
  let g := phaseGenerator n
  have np : 0<n := by omega
  have ha : a≠0 := mul_ne_zero (by exact_mod_cast rpos.ne') (Complex.exp_ne_zero _)
  have unit : ‖g‖=1 := generator_norm n
  let f := normalizeEmbedding O a g ha unit
  have fO : f O=0 := by simp [f,normalizeEmbedding,normalizePoint]
  have site (x : Plane) (hx : x∈T) : ∃j<2*m, f x = g^(j+1) := by
    obtain ⟨j,hj,hx,hy⟩ := (coords x).mp hx
    let t := 2*Real.pi*(j:ℝ)/n
    have p : complexPoint x=complexPoint O+(R:ℂ)*spin (θ+t) := by
      apply Complex.ext
      · simpa only [complexPoint,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,sub_zero,spin,Complex.exp_ofReal_mul_I_re,t] using hx
      · simpa only [complexPoint,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,add_zero,spin,Complex.exp_ofReal_mul_I_im,t] using hy
    have form : complexPoint x-complexPoint O=a*g^j := by
      rw [p,add_sub_cancel_left,spin_add]
      change (R:ℂ)*(spin θ*spin t)=((R:ℂ)*spin θ)*phaseGenerator n^j
      rw [generator_power,mul_assoc]
    refine ⟨j,hj,?_⟩
    change (complexPoint x-complexPoint O)/a*g=g^(j+1)
    rw [form,pow_succ,mul_comm a (g^j),mul_div_cancel_right₀ _ ha]
  have root : g^n=1 := (Complex.isPrimitiveRoot_exp n np.ne').pow_eq_one
  have circle (x : Plane) (hx : x∈T) : ‖f x‖=1 := by
    obtain ⟨j,_,eq⟩ := site x hx
    rw [eq,norm_pow,unit,one_pow]
  refine ⟨O,f,‖a‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr ha),normalize_dist O a g unit,fO,circle,?_⟩
  let K := (Finset.univ : Finset (Fin n)).image (direction n 0)
  have roots (z : ℂ) : z∈K ↔ z^n=1 := by
    change z∈Finset.univ.image (direction n 0) ↔ _
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    change z∈Set.range (direction n 0) ↔ z∈powerRoots n
    rw [Erdos132.RegularRootParameters.range_direction_zero np]
  have cap : K.card≤n := Finset.card_image_le.trans (by simp)
  have sub : T.map f⊆K := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨j,_,eq⟩ := site x hx
    apply (roots _).mpr
    rw [eq,←pow_mul,Nat.mul_comm (j+1) n,pow_mul,root,one_pow]
  have tsize : (T.map f).card=2*m := by rw [Finset.card_map,size]
  rcases side with full|odd
  · have eq : T.map f=K := Finset.eq_of_subset_of_card_le sub (by omega)
    exact Or.inl ⟨full,fun z=>by rw [eq]; exact roots z⟩
  · have single : (1:ℂ)∈K := (roots _).mpr (one_pow _)
    have smaller : T.map f⊆K.erase 1 := by
      intro z hz
      refine Finset.mem_erase.mpr ⟨?_,sub hz⟩
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨j,hj,eq⟩ := site x hx
      intro bad
      have dvd := ((Complex.isPrimitiveRoot_exp n np.ne').pow_eq_one_iff_dvd (j+1)).mp (eq.symm.trans bad)
      have le := Nat.le_of_dvd (by omega : 0<j+1) dvd
      omega
    have erased := Finset.card_erase_of_mem single
    have eq : T.map f=K.erase 1 := Finset.eq_of_subset_of_card_le smaller (by omega)
    exact Or.inr ⟨odd,fun z=>by rw [eq,Finset.mem_erase,roots,and_comm]⟩

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.physical_regular_chart
