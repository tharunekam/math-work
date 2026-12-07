import SplitTerminalMatching

namespace Erdos132.SplitTerminalDVR
open Finset Erdos132.PlanarGram RamifiedLeadingNorm RamifiedGradeBlocks
open BinaryValuationLevels SplitTerminalMatching
open OMA.S_erdos_132 (rareDistances)

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The valuation of an element, extracted using the already defined
even norm level on its square. Only nonzero arguments will be used. -/
noncomputable def depth (rho : R →+* ZMod 2) (pi x : R) : ℕ :=
  normLevel rho pi (x*x)

theorem depth_of_leading (rho : R →+* ZMod 2) (pi : R)
    (pn : pi ≠ 0) (pz : rho pi = 0)
    {x : R} {k : ℕ} {d : ZMod 2} (dn : d ≠ 0)
    (h : Leading rho pi x k d) : depth rho pi x = k := by
  obtain ⟨u,hu,ru⟩ := h
  have lead : Leading rho pi (x*x) (k+k) (d*d) := by
    refine ⟨u*u,?_,?_⟩
    · rw [hu,pow_add]
      ring
    · rw [map_mul,ru]
  exact level_of_leading rho pi _ pn pz k (d*d) (mul_ne_zero dn dn) lead

theorem depth_mul (rho : R →+* ZMod 2) (pi : R)
    (pn : pi ≠ 0) (pz : rho pi = 0)
    (complete : LeadingComplete rho pi) {x y : R}
    (nx : x ≠ 0) (ny : y ≠ 0) :
    depth rho pi (x*y) = depth rho pi x + depth rho pi y := by
  obtain ⟨a,d,dn,ha⟩ := complete x nx
  obtain ⟨b,f,fn,hb⟩ := complete y ny
  have ea := depth_of_leading rho pi pn pz dn ha
  have eb := depth_of_leading rho pi pn pz fn hb
  obtain ⟨u,hu,ru⟩ := ha
  obtain ⟨v,hv,rv⟩ := hb
  have lead : Leading rho pi (x*y) (a+b) (d*f) := by
    refine ⟨u*v,?_,?_⟩
    · rw [hu,hv,pow_add]
      ring
    · rw [map_mul,ru,rv]
  rw [ea,eb]
  exact depth_of_leading rho pi pn pz (mul_ne_zero dn fn) lead

theorem depth_zero_iff (rho : R →+* ZMod 2) (pi : R)
    (pn : pi ≠ 0) (pz : rho pi = 0)
    (complete : LeadingComplete rho pi) (x : R) (nx : x ≠ 0) :
    depth rho pi x = 0 ↔ rho x ≠ 0 := by
  obtain ⟨k,d,dn,lead⟩ := complete x nx
  have eq := depth_of_leading rho pi pn pz dn lead
  obtain ⟨u,hu,ru⟩ := lead
  constructor
  · intro h
    have hk : k=0 := eq.symm.trans h
    subst k
    simpa [hu,ru] using dn
  · intro h
    by_contra hn
    have kn : k ≠ 0 := fun e => hn (eq.trans e)
    exact h (by rw [hu,map_mul,map_pow,pz,zero_pow kn,zero_mul])

/-- The actual leading-factor model implies binary strict improvement
for two equal first-difference depths, on any injectively mapped set. -/
theorem deeper_on_sites (rho : R →+* ZMod 2) (pi : R)
    (pn : pi ≠ 0) (pz : rho pi = 0)
    (complete : LeadingComplete rho pi) (A : Finset Plane)
    (z : Plane → R) (inj : Set.InjOn z (A : Set Plane))
    (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A)
    (w : Plane) (hw : w∈A) (xy : x≠y) (xw : x≠w) (yw : y≠w)
    (eq : depth rho pi (z x-z y) = depth rho pi (z x-z w)) :
    depth rho pi (z x-z y) < depth rho pi (z y-z w) := by
  let v (s t : Plane) := depth rho pi (z s-z t)
  let pref (k : ℕ) (s : Plane) := Prefix pi k (z s)
  let bit (k : ℕ) (s : Plane) := decide (digit rho pi k (z s)=0)
  have ge (s : Plane) (hs : s∈A) (t : Plane) (ht : t∈A)
      (ne : s≠t) (k : ℕ) : k≤v s t ↔ pref k s=pref k t := by
    have sep : z s≠z t := fun e => ne (inj hs ht e)
    simpa [v,pref,depth] using
      (level_ge_iff rho pi 1 (RingHom.id R) (by simp) pn pz
        (by simp) (by intro a ha; simpa using ha) complete (z s) (z t) sep k)
  have exact_model (s : Plane) (hs : s∈A) (t : Plane) (ht : t∈A)
      (ne : s≠t) (k : ℕ) :
      v s t=k ↔ pref k s=pref k t ∧ bit k s≠bit k t := by
    have sep : z s≠z t := fun e => ne (inj hs ht e)
    have h := first_level_iff rho pi 1 (RingHom.id R) (by simp) pn pz
      (by simp) (by intro a ha; simpa using ha) complete (z s) (z t) sep k
    change v s t=k ↔ _
    have h' : v s t=k ↔ pref k s=pref k t ∧
      digit rho pi k (z s) ≠ digit rho pi k (z t) := by
        simpa [v,pref,depth] using h
    rw [h']
    have flip : digit rho pi k (z s) ≠ digit rho pi k (z t) ↔
        bit k s ≠ bit k t := by
      exact ⟨fun e => (SplitDyadicNorm.residue_diff _ _).mp (sub_ne_zero.mpr e),
        fun e => sub_ne_zero.mp ((SplitDyadicNorm.residue_diff _ _).mpr e)⟩
    rw [flip]
  exact binary_deeper A v pref bit ge exact_model x hx y hy w hw xy xw yw
    (v x y) rfl eq.symm

/-- An actual DVR with a specified binary residue homomorphism has
all the required leading coefficients. The residue equivalence is
expressed by its exact nonzero-unit detection property. -/
theorem complete_of_dvr [IsDiscreteValuationRing R]
    (rho : R →+* ZMod 2) (pi : R) (hp : Irreducible pi)
    (detect : ∀ x : R, rho x ≠ 0 ↔ IsUnit x) :
    LeadingComplete rho pi := by
  intro x nx
  obtain ⟨k,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible nx hp
  refine ⟨k,rho (u:R),(detect (u:R)).mpr u.isUnit,(u:R),?_,rfl⟩
  simpa only [mul_comm] using hu

/-- Actual norm-product scores yield the same scalar grade on all
edges of a fixed physical length. Both local embeddings are injective
on the sites; their weak-approximation normalization is external. -/
theorem product_grade (rho : R →+* ZMod 2) (pi : R)
    (pn : pi ≠ 0) (pz : rho pi = 0) (complete : LeadingComplete rho pi)
    (A : Finset Plane) (z w : Plane → R)
    (iz : Set.InjOn z (A:Set Plane)) (iw : Set.InjOn w (A:Set Plane))
    (score : ℝ → R)
    (scores : ∀ x∈A, ∀ y∈A, score (dist x y)=(z x-z y)*(w x-w y))
    (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
    depth rho pi (score (dist x y)) =
      depth rho pi (z x-z y)+depth rho pi (w x-w y) := by
  rw [scores x hx y hy]
  exact depth_mul rho pi pn pz complete
    (sub_ne_zero.mpr (fun e => ne (iz hx hy e)))
    (sub_ne_zero.mpr (fun e => ne (iw hx hy e)))

/-- A normalized product of two binary local coordinates has a rare
unit-grade length as soon as both first residues vary. -/
theorem unit_grade_rare (rho : R →+* ZMod 2) (pi : R)
    (pn : pi ≠ 0) (pz : rho pi = 0) (complete : LeadingComplete rho pi)
    (A : Finset Plane) (z w : Plane → R)
    (iz : Set.InjOn z (A:Set Plane)) (iw : Set.InjOn w (A:Set Plane))
    (score : ℝ → R)
    (scores : ∀ x∈A, ∀ y∈A, score (dist x y)=(z x-z y)*(w x-w y))
    (ha : ∃ x∈A, ∃ y∈A, rho (z x) ≠ rho (z y))
    (hb : ∃ x∈A, ∃ y∈A, rho (w x) ≠ rho (w y)) :
    ∃ d∈rareDistances A, depth rho pi (score d)=0 := by
  let a (x : Plane) := decide (rho (z x)=0)
  let b (x : Plane) := decide (rho (w x)=0)
  have model (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
      depth rho pi (score (dist x y))=0 ↔
        (a x == b x)=(a y == b y) ∧ a x≠a y := by
    have nz : z x-z y≠0 := sub_ne_zero.mpr (fun e => ne (iz hx hy e))
    have nw : w x-w y≠0 := sub_ne_zero.mpr (fun e => ne (iw hx hy e))
    rw [scores x hx y hy,depth_zero_iff rho pi pn pz complete _ (mul_ne_zero nz nw),
      map_mul,map_sub,map_sub,←SplitDyadicNorm.both_flip]
    constructor
    · intro h
      have h₁ : rho (z x)-rho (z y)≠0 := fun e => h (by rw [e,zero_mul])
      have h₂ : rho (w x)-rho (w y)≠0 := fun e => h (by rw [e,mul_zero])
      exact ⟨(SplitDyadicNorm.residue_diff _ _).mp h₁,
        (SplitDyadicNorm.residue_diff _ _).mp h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact mul_ne_zero ((SplitDyadicNorm.residue_diff _ _).mpr h₁)
        ((SplitDyadicNorm.residue_diff _ _).mpr h₂)
  have h₁ : ∃ x∈A, ∃ y∈A, a x≠a y := by
    obtain ⟨x,hx,y,hy,e⟩ := ha
    exact ⟨x,hx,y,hy,(SplitDyadicNorm.residue_diff _ _).mp (sub_ne_zero.mpr e)⟩
  have h₂ : ∃ x∈A, ∃ y∈A, b x≠b y := by
    obtain ⟨x,hx,y,hy,e⟩ := hb
    exact ⟨x,hx,y,hy,(SplitDyadicNorm.residue_diff _ _).mp (sub_ne_zero.mpr e)⟩
  obtain ⟨x,hx,y,hy,ex,ey⟩ := SplitDyadicNorm.simultaneous_flip A a b h₁ h₂
  have ne : x≠y := fun e => ex (congrArg a e)
  exact rare_binary_grade A (fun d => depth rho pi (score d))
    (fun t => a t == b t) a 0 model
    ⟨x,hx,y,hy,ne,(model x hx y hy ne).mpr
      ((SplitDyadicNorm.both_flip _ _ _ _).mp ⟨ex,ey⟩)⟩

/-- Local-ring endpoint: every positive terminal length having at most
two ordered splits yields a second rare length. The valuation itself
is computed from an actual DVR; no abstract depth axioms are needed. -/
theorem two_rare_dvr_product [IsDiscreteValuationRing R]
    (rho : R →+* ZMod 2) (pi : R) (hp : Irreducible pi)
    (detect : ∀ x : R, rho x ≠ 0 ↔ IsUnit x)
    (A : Finset Plane) (z w : Plane → R)
    (iz : Set.InjOn z (A:Set Plane)) (iw : Set.InjOn w (A:Set Plane))
    (score : ℝ → R)
    (scores : ∀ x∈A, ∀ y∈A, score (dist x y)=(z x-z y)*(w x-w y))
    (ha : ∃ x∈A, ∃ y∈A, rho (z x) ≠ rho (z y))
    (hb : ∃ x∈A, ∃ y∈A, rho (w x) ≠ rho (w y))
    (K : ℕ) (positive : 0<K)
    (upper : ∀ x∈A, ∀ y∈A, x≠y →
      depth rho pi (score (dist x y))≤K)
    (d : ℝ) (hd : d∈A.offDiag.image (fun p => dist p.1 p.2))
    (dg : depth rho pi (score d)=K)
    (T : Finset ℕ) (small : T.card≤2)
    (splits : ∀ x∈A, ∀ y∈A, x≠y → dist x y=d →
      depth rho pi (z x-z y)∈T) :
    2≤(rareDistances A).card := by
  have pz : rho pi=0 := by
    by_contra e
    exact hp.not_isUnit ((detect pi).mp e)
  have comp := complete_of_dvr rho pi hp detect
  let l (x y : Plane) := depth rho pi (z x-z y)
  let r (x y : Plane) := depth rho pi (w x-w y)
  have product (x : Plane) (hx : x∈A) (y : Plane) (hy : y∈A) (ne : x≠y) :
      depth rho pi (score (dist x y))=l x y+r x y :=
    product_grade rho pi hp.ne_zero pz comp A z w iz iw score scores x hx y hy ne
  apply two_rare_of_terminal_two_splits A l r
    (deeper_on_sites rho pi hp.ne_zero pz comp A z iz)
    (deeper_on_sites rho pi hp.ne_zero pz comp A w iw)
    (fun e => depth rho pi (score e)) K positive _ d hd dg T small
  · intro x hx y hy ne
    rw [←product x hx y hy ne]
    exact upper x hx y hy ne
  · intro x hx y hy ne eq
    refine ⟨?_,splits x hx y hy ne eq⟩
    rw [←product x hx y hy ne,eq,dg]
  · exact unit_grade_rare rho pi hp.ne_zero pz comp A z w iz iw score scores ha hb

end Erdos132.SplitTerminalDVR

#print axioms Erdos132.SplitTerminalDVR.depth_of_leading
#print axioms Erdos132.SplitTerminalDVR.depth_mul
#print axioms Erdos132.SplitTerminalDVR.depth_zero_iff
#print axioms Erdos132.SplitTerminalDVR.deeper_on_sites
#print axioms Erdos132.SplitTerminalDVR.complete_of_dvr
#print axioms Erdos132.SplitTerminalDVR.product_grade
#print axioms Erdos132.SplitTerminalDVR.unit_grade_rare
#print axioms Erdos132.SplitTerminalDVR.two_rare_dvr_product
