import FiveFreyInertiaTransport

open scoped BigOperators
namespace BealCM.FiveFibre

theorem normal_frey_chart {R : Type*} [CommRing R] (rs r₀ lambda b x : R) (r D : Fin 5→R)
    (hD : ∀j,lambda*D j=r j-r₀) :
    (r₀+lambda*b*x-rs)*(∏ j:Fin 5,r₀+lambda*b*x-r j)=
      lambda^5*((r₀-rs+lambda*b*x)*(∏ j:Fin 5,b*x-D j)) := by
  have hr (j : Fin 5) : r₀+lambda*b*x-r j=lambda*(b*x-D j) := by linear_combination hD j
  simp_rw [hr]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  ring

theorem normal_ordinate {R : Type*} [CommRing R] (η lambda b : R) (hh : η^2=lambda) :
    (η^5*b^3)^2=lambda^5*b^6 := by rw [←hh]; ring

/-- Choosing the integral denominators λβ and η⁵β³, η²=lambda, removes the
square root of the unit factor at the sixth branch altogether. After
reduction both sides have the same nonzero β⁶ coefficient. -/
theorem normalized_geometric_frey {R k : Type*} [CommRing R] [Field k] [CharP k 5]
    (red : R→+*k) (b r₀ rs lambda : R) (D : Fin 5→R) (hb : red b≠0)
    (hλ : red lambda=0) (hr₀ : red r₀=red b) (hs : red rs=0)
    (hD : ∀j, red (D j)=red b*(j.val:k)) (x v : k) :
    ((red b)^6*v^2=(red r₀-red rs+red lambda*red b*x)*(∏ j:Fin 5,red b*x-red (D j))) ↔
      v^2=x^5-x := by
  have H := residue_branch_polynomial red b 0 D (map_zero _) hD x
  simp only [map_zero,zero_mul,add_zero,one_mul] at H
  rw [hr₀,hs,hλ,sub_zero,zero_mul,zero_mul,add_zero,H]
  have rhs : red b*(red b^5*(x^5-x))=red b^6*(x^5-x) := by ring
  rw [rhs]
  exact mul_right_inj' (pow_ne_zero _ hb)

/-- The concrete tame lift η ↦ iζ²η lies above ζ ↦ ζ⁴ and maps η⁵ to
iη⁵. In particular its square is the hyperelliptic involution. -/
theorem square_root_cyclotomic_lift {R : Type*} [CommRing R] (z η i : R)
    (hz : z^5=1) (hη : η^2=z-1) (hi : i^2= -1) :
    (i*z^2*η)^2=z^4-1 ∧ (i*z^2*η)^5=i*η^5 ∧ (i*(z^4)^2)*(i*z^2)= -1 := by
  have hz₁₀ : z^10=1 := by rw [show 10=5*2 by decide,pow_mul,hz,one_pow]
  have hi₅ : i^5=i := by calc i^5=(i^2)^2*i := by ring
                               _=i := by rw [hi]; ring
  constructor
  · linear_combination z^4*η^2*hi-z^4*hη-hz
  constructor
  · calc (i*z^2*η)^5=i^5*z^10*η^5 := by ring
         _=_ := by rw [hi₅,hz₁₀, mul_one]
  · calc (i*(z^4)^2)*(i*z^2)=i^2*z^10 := by ring
         _= -1 := by rw [hi,hz₁₀,mul_one]

/-- Exactly how the normalized ordinate η⁵β³ transforms upstairs. Its
wild scalar is ζ³ and its tame scalar is i. -/
theorem normalized_ordinate_action {R : Type*} [CommRing R] (T Q : R→+*R)
    (z η b i : R) (hz : z^5=1) (hη : η^2=z-1) (hi : i^2= -1)
    (tη : T η=η) (tb : T b=z*b) (qη : Q η=i*z^2*η) (qb : Q b=b) :
    T (η^5*b^3)=z^3*(η^5*b^3) ∧ Q (η^5*b^3)=i*(η^5*b^3) := by
  obtain ⟨_,hq,_⟩ := square_root_cyclotomic_lift z η i hz hη hi
  simp only [map_mul,map_pow,tη,tb,qη,qb,hq]
  constructor <;> ring

#print axioms normal_frey_chart
#print axioms normalized_geometric_frey
#print axioms square_root_cyclotomic_lift
#print axioms normalized_ordinate_action
end BealCM.FiveFibre
