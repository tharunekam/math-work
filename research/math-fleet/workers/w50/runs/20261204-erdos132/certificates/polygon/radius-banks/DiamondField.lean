import DiamondIndependent

namespace Erdos132.DiamondField
open Finset
open scoped ComplexConjugate Classical

/-- Five distinct ordered zeros force every normalized coefficient
into any coefficient field containing their four Laurent monomials. -/
theorem normalized (K : IntermediateField ℚ ℂ) (S : Finset (ℂ×ℂ)) (b c e h : ℂ)
    (bn : b≠0) (cn : c≠0) (en : e≠0) (hn : h≠0)
    (large : 4<S.card) (nz : ∀p∈S,p.1≠0 ∧ p.2≠0)
    (inside : ∀p∈S,p.1∈K ∧ p.2∈K)
    (eq : ∀p∈S,DiamondPhysical.diamond 1 b c e h p.1 p.2=0) :
    b∈K ∧ c∈K ∧ e∈K ∧ h∈K := by
  classical
  have stay (t:ℂ) (place : (t=b ∨ t=c) ∨ (t=e ∨ t=h)) : t∈K := by
    by_contra outside
    let V : Submodule K ℂ := (Algebra.linearMap K ℂ).range
    have beyond : t∉V := by
      rintro ⟨w,hw⟩
      apply outside
      rw [←hw]
      exact w.property
    obtain ⟨f,ft,kill⟩ := Submodule.exists_dual_map_eq_bot_of_notMem beyond inferInstance
    have oneMem : (1:ℂ)∈V := ⟨(1:K),map_one (algebraMap K ℂ)⟩
    have oneZero : f (1:ℂ)=0 := by
      have hm : f (1:ℂ)∈V.map f := ⟨(1:ℂ),oneMem,rfl⟩
      simpa only [kill,Submodule.mem_bot] using hm
    let F : ℂ→ₗ[K]ℂ := (Algebra.linearMap K ℂ).comp f
    have fn : F t≠0 := by
      intro zero
      change (algebraMap K ℂ) (f t)=0 at zero
      exact ft ((algebraMap K ℂ).injective (zero.trans (map_zero _).symm))
    have f1 : F (1:ℂ)=0 := by
      change (algebraMap K ℂ) (f 1)=0
      rw [oneZero,map_zero]
    have times (z x:ℂ) (xm:x∈K) : F(z*x)=F z*x := by
      let X:K:=⟨x,xm⟩
      calc
        F(z*x)=F(X • z) := congrArg F (mul_comm z x)
        _=X • F z := F.map_smul X z
        _=F z*x := mul_comm _ _
    have divs (z x:ℂ) (xm:x∈K) : F(z/x)=F z/x := by
      simpa only [div_eq_mul_inv] using times z x⁻¹ (K.inv_mem xm)
    have other : (F b≠0 ∨ F c≠0) ∨ (F e≠0 ∨ F h≠0) := by
      rcases place with (rfl|rfl)|(rfl|rfl)
      · exact Or.inl (Or.inl fn)
      · exact Or.inl (Or.inr fn)
      · exact Or.inr (Or.inl fn)
      · exact Or.inr (Or.inr fn)
    have cap := DiamondIndependent.four_any S 1 b c e h (F b) (F c) (F e) (F h)
      one_ne_zero bn cn en hn other nz eq (by
        intro p hp
        obtain ⟨xm,ym⟩ := inside p hp
        have applied := congrArg F (eq p hp)
        simpa only [DiamondPhysical.diamond,map_add,map_zero,f1,times b _ xm,divs c _ xm,
          times e _ ym,divs h _ ym] using applied)
    omega
  exact ⟨stay b (Or.inl (Or.inl rfl)),stay c (Or.inl (Or.inr rfl)),
    stay e (Or.inr (Or.inl rfl)),stay h (Or.inr (Or.inr rfl))⟩

/-- Any five actual ordered comparisons of two unit-circle point
sets force both different-radius observers into the field containing
those sites. No finite-order or field-conjugation hypothesis appears. -/
theorem observers (K : IntermediateField ℚ ℂ) (S : Finset (ℂ×ℂ)) {p q : ℂ}
    (pn : p≠0) (qn : q≠0) (diff : ‖p‖≠‖q‖) (large : 4<S.card)
    (inside : ∀i∈S,i.1∈K ∧ i.2∈K) (units : ∀i∈S,‖i.1‖=1 ∧ ‖i.2‖=1)
    (equal : ∀i∈S,dist p i.1=dist q i.2) : p∈K ∧ q∈K := by
  classical
  let a := p*conj p-q*conj q
  let b := (-conj p)/a
  let c := (-p)/a
  let e := conj q/a
  let h := q/a
  have an : a≠0 := by
    intro zero
    have squares : p*conj p=q*conj q := sub_eq_zero.mp zero
    simp only [Complex.mul_conj] at squares
    have realEq := Complex.ofReal_injective squares
    simp only [Complex.normSq_eq_norm_sq] at realEq
    apply diff
    nlinarith only [realEq,norm_nonneg p,norm_nonneg q]
  have keep {v:ℂ} (nv:v≠0) : conj v≠0 := fun eq =>
    nv ((starRingEnd ℂ).injective (eq.trans (map_zero _).symm))
  have unitNZ {z:ℂ} (u : ‖z‖=1) : z≠0 := by
    rintro rfl
    rw [norm_zero] at u
    exact zero_ne_one u
  obtain ⟨kb,kc,ke,kh⟩ := normalized K S b c e h
    (div_ne_zero (neg_ne_zero.mpr (keep pn)) an) (div_ne_zero (neg_ne_zero.mpr pn) an)
    (div_ne_zero (keep qn) an) (div_ne_zero qn an) large
    (fun i hi => ⟨unitNZ (units i hi).1,unitNZ (units i hi).2⟩) inside (by
      rintro ⟨x,y⟩ hit
      obtain ⟨xu,yu⟩ := units (x,y) hit
      have orig := (DiamondPhysical.equality_iff xu yu).mp (equal (x,y) hit)
      change a+(-conj p)*x+(-p)/x+conj q*y+q/y=0 at orig
      calc
        _=(a+(-conj p)*x+(-p)/x+conj q*y+q/y)/a := by
          dsimp only [DiamondPhysical.diamond,b,c,e,h]
          field_simp [an,unitNZ xu,unitNZ yu] <;> ring
        _=0 := by rw [orig,zero_div])
  have rev : b*c-e*h=a⁻¹ := by
    dsimp only [b,c,e,h]
    field_simp [an]
    dsimp [a] <;> ring
  have ai : a⁻¹∈K := rev ▸ K.sub_mem (K.mul_mem kb kc) (K.mul_mem ke kh)
  have ka : a∈K := by simpa only [inv_inv] using K.inv_mem ai
  have pp : -(c*a)=p := by dsimp only [c]; rw [div_mul_cancel₀ _ an,neg_neg]
  have qq : h*a=q := div_mul_cancel₀ _ an
  exact ⟨pp ▸ K.neg_mem (K.mul_mem kc ka),qq ▸ K.mul_mem kh ka⟩

end Erdos132.DiamondField
#print axioms Erdos132.DiamondField.normalized
#print axioms Erdos132.DiamondField.observers
