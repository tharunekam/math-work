import Init

namespace A087597.W125.UniformEdges

private theorem strip_common_eleven (u k : Int) (h : 99*u=121*k) : u%11=0 := by omega

private theorem alternating_unit (s t : Int) (ds : 0≤s ∧ s<10) (dt : 0≤t ∧ t<10) (different : s≠t) : (s+10*t)%11≠0 := by omega

private theorem modulo_eleven (a b a' b' : Int) (ha : a%11=a'%11) (hb : b%11=b'%11) :
    (a*b)%11=(a'*b')%11 := by
  rw [Int.mul_emod,Int.mul_emod a' b',ha,hb]

private theorem square_unit_eleven : ∀ (x y : Fin 11), (x.val : Int) ≠ 0 →
    ((x.val : Int)*((y.val : Int)*(y.val : Int)))%11=0 → (y.val : Int)=0 := by decide

/-- Two distinct alternating digits have no presentation with a reduced
square denominator. Any equation (s+10t)/99 = u/v² forces 11 | u,v. -/
theorem alternating_forces_common_eleven (s t u v : Int)
    (ds : 0≤s ∧ s<10) (dt : 0≤t ∧ t<10) (different : s≠t)
    (eqn : 99*u=(s+10*t)*(v*v)) : u%11=0 ∧ v%11=0 := by
  let x := s+10*t
  let a : Fin 11 := ⟨(x%11).toNat,by omega⟩
  let b : Fin 11 := ⟨(v%11).toNat,by omega⟩
  have ha : (a.val : Int)=x%11 := by dsimp [a]; omega
  have hb : (b.val : Int)=v%11 := by dsimp [b]; omega
  have hx : x%11≠0 := alternating_unit s t ds dt different
  have ht : (x*(v*v))%11=0 := by change ((s+10*t)*(v*v))%11=0; rw [←eqn]; omega
  have hx' : x%11=(x%11)%11 := by omega
  have hv' : v%11=(v%11)%11 := by omega
  have reduced := modulo_eleven _ _ _ _ hx' (modulo_eleven _ _ _ _ hv' hv')
  have test := square_unit_eleven a b
  rw [ha,hb] at test
  have hv : v%11=0 := test hx (reduced.symm.trans ht)
  let z := v/11
  have hz : v=11*z := by dsimp [z]; omega
  have he : v*v=121*(z*z) := by
    calc v*v=(11*z)*(11*z) := by rw [←hz]
         _=(11*11)*(z*z) := by ac_rfl
         _=121*(z*z) := rfl
  have clear : 99*u=121*(x*(z*z)) := by
    calc 99*u = x*(v*v) := eqn
         _=x*(121*(z*z)) := by rw [he]
         _=121*(x*(z*z)) := by ac_rfl
  exact ⟨strip_common_eleven u _ clear,hv⟩

#print axioms alternating_forces_common_eleven

end A087597.W125.UniformEdges
