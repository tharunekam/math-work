import ScarceTriangleReflection

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset ComplexConjugate
open scoped Classical
open Erdos132.ScarceColourCover (Plane)
open Erdos132.RegularRingCoordinates (chart polygon rootValue site root_norm)

/-- Two distinct unit-circle sites at equal distance from an arbitrary
off-center observer determine the same reflection axis via their product. -/
theorem unit_observer_product {w u v : ℂ} (uv : u≠v) (nu : ‖u‖=1) (nv : ‖v‖=1)
    (equidistant : ‖w-u‖=‖w-v‖) : u*v*conj w=w := by
  have square (z : ℂ) : z*conj z=((‖z‖^2 : ℝ):ℂ) := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have uu : u*conj u=1 := by rw [square,nu];norm_num
  have vv : v*conj v=1 := by rw [square,nv];norm_num
  have measure : (w-u)*conj (w-u)=(w-v)*conj (w-v) := by rw [square,square,equidistant]
  rw [map_sub,map_sub] at measure
  have balance : w*conj u-w*conj v+u*conj w-v*conj w=0 := by linear_combination -measure+uu-vv
  have fact : (u-v)*(u*v*conj w-w)=0 := by
    calc
      _ = (u*conj w-v*conj w)*(u*v)+w*((u*conj u)*v-(v*conj v)*u) := by rw [uu,vv];ring
      _ = (w*conj u-w*conj v+u*conj w-v*conj w)*(u*v) := by ring
      _ = 0 := by rw [balance,zero_mul]
  exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr uv))

/-- Pairing all spokes from an external observer forces a single actual
reflection on the full regular polygon; it restricts to the retained sites. -/
theorem double_observer_regular_reflection {n : ℕ} [NeZero n] (c a : ℂ) (ha : a≠0)
    (T : Finset Plane) (grid : T⊆polygon n c a ha) (occupied : T.Nonempty)
    (x : Plane) (off : x≠chart c)
    (twins : ∀p∈T,∃q∈T,p≠q ∧ dist x p=dist x q) :
    ∃k : rootsOfUnity n ℂ,∀i,site n c a ha i∈T → site n c a ha (k/i)∈T := by
  classical
  let f := site n c a ha
  let w := (chart.symm x-c)/a
  have rep : x=chart (c+a*w) := by
    have h : c+a*w=chart.symm x := by dsimp [w];field_simp [ha] <;> ring
    rw [h,chart.apply_symm_apply]
  have wn : w≠0 := by intro zero; apply off; simpa [zero] using rep
  have nc : conj w≠0 := by intro zero; apply wn; simpa using congrArg (fun z : ℂ=>conj z) zero
  have measure (i : rootsOfUnity n ℂ) : dist x (f i)=‖a‖*‖w-rootValue i‖ := by
    rw [rep]
    change dist (chart (c+a*w)) (chart (c+a*rootValue i))=_
    rw [chart.dist_map,dist_eq_norm,show c+a*w-(c+a*rootValue i)=a*(w-rootValue i) by ring,norm_mul]
  have inj : Function.Injective (rootValue (n:=n)) := fun _ _ e=>Subtype.ext (Units.ext e)
  have twin (i : rootsOfUnity n ℂ) (hi : f i∈T) :
      ∃j : rootsOfUnity n ℂ,f j∈T ∧ i≠j ∧ rootValue i*rootValue j*conj w=w := by
    obtain ⟨p,hp,ne,eq⟩ := twins _ hi
    obtain ⟨j,_,jp⟩ := mem_map.mp (grid hp)
    change f j=p at jp
    subst p
    have ij : i≠j := fun e=>ne (congrArg f e)
    rw [measure,measure] at eq
    exact ⟨j,hp,ij,unit_observer_product (inj.ne ij) (root_norm i) (root_norm j)
      (mul_left_cancel₀ (norm_ne_zero_iff.mpr ha) eq)⟩
  obtain ⟨p,hp⟩ := occupied
  obtain ⟨i,_,ip⟩ := mem_map.mp (grid hp)
  change f i=p at ip
  subst p
  obtain ⟨j,_,_,base⟩ := twin i hp
  refine ⟨i*j,?_⟩
  intro u hu
  obtain ⟨v,hv,_,key⟩ := twin u hu
  have complexEq : rootValue i*rootValue j=rootValue u*rootValue v :=
    mul_right_cancel₀ nc (base.trans key.symm)
  have eq : i*j=u*v := inj complexEq
  have result : i*j/u=v := by rw [eq];simp [mul_comm]
  rw [result]
  exact hv

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.unit_observer_product
#print axioms Erdos132.NearPerfectMatching.double_observer_regular_reflection
