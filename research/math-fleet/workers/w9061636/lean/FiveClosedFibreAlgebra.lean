import FiveClosedIntegralFibre

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Nil8 := Radical 8 (0:ZMod 5)
abbrev Nil40 := Radical 5 (0:Nil8)
abbrev nilC : ZMod 5→+*Nil40 := (inclusion 5 (0:Nil8)).comp (inclusion 8 (0:ZMod 5))
abbrev hNil : Nil40 := inclusion 5 (0:Nil8) (generator 8 (0:ZMod 5))
abbrev dNil : Nil40 := generator 5 (0:Nil8)
@[simp] theorem hNil_eighth : hNil^8=0 := by rw [hNil,←map_pow,generator_pow,map_zero,map_zero]
@[simp] theorem dNil_fifth : dNil^5=0 := by rw [dNil,generator_pow,map_zero]
private theorem nil_five : (5:Nil40)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg nilC (by decide : (5:ZMod 5)=0)

private theorem nil_zeta_poly : (1+hNil^2)^4+(1+hNil^2)^3+(1+hNil^2)^2+(1+hNil^2)+1=0 := by
  linear_combination hNil_eighth+(hNil^6+2*hNil^4+2*hNil^2+1)*nil_five

def toNilCyclo : Cyclo (ZMod 5)→+*Nil40 := AdjoinRoot.lift nilC (1+hNil^2) (by
  simpa [fifthCycloPoly] using nil_zeta_poly)
@[simp] theorem toNilCyclo_base (x:ZMod 5) : toNilCyclo (baseMap (ZMod 5) x)=nilC x := AdjoinRoot.lift_of _
@[simp] theorem toNilCyclo_zeta : toNilCyclo (zeta (ZMod 5))=1+hNil^2 := AdjoinRoot.lift_root _

def toNilKummer (a:ZMod 5) : KummerRing a→+*Nil40 :=
  radicalMap 5 (baseMap (ZMod 5) a) toNilCyclo (nilC a+dNil) (by
    have h : (nilC a)^5=nilC a := by rw [←map_pow,ZMod.pow_card]
    rw [toNilCyclo_base]
    linear_combination h+dNil_fifth+
      ((nilC a)^4*dNil+2*(nilC a)^3*dNil^2+2*(nilC a)^2*dNil^3+nilC a*dNil^4)*nil_five)
@[simp] theorem toNilKummer_base (a:ZMod 5) (v:Cyclo (ZMod 5)) :
    toNilKummer a (cycloMap a v)=toNilCyclo v := radicalMap_inclusion _ _ _ _ _ _
@[simp] theorem toNilKummer_beta (a:ZMod 5) : toNilKummer a (beta a)=nilC a+dNil := radicalMap_generator _ _ _ _ _

def toNil (a:ZMod 5) : BinaryRing a→+*Nil40 :=
  radicalMap 2 (zetaK a-1) (toNilKummer a) hNil (by simp [zetaK])
@[simp] theorem toNil_base (a:ZMod 5) (v:KummerRing a) : toNil a (kummerMap a v)=toNilKummer a v :=
  radicalMap_inclusion _ _ _ _ _ _
@[simp] theorem toNil_eta (a:ZMod 5) : toNil a (eta a)=hNil := radicalMap_generator _ _ _ _ _

def fromNil8 (a:ZMod 5) : Nil8→+*BinaryRing a :=
  radicalMap 8 (0:ZMod 5) (constantHom a) (eta a) (by rw [map_zero]; exact (closed_fibre_nilpotents a).1)
def fromNil (a:ZMod 5) : Nil40→+*BinaryRing a :=
  radicalMap 5 (0:Nil8) (fromNil8 a) (betaB a-constant a a) (by rw [map_zero]; exact (closed_fibre_nilpotents a).2)
@[simp] theorem fromNil_base (a x:ZMod 5) : fromNil a (nilC x)=constant a x := by
  simp [fromNil,nilC,fromNil8]
@[simp] theorem fromNil_h (a:ZMod 5) : fromNil a hNil=eta a := by simp [fromNil,fromNil8,hNil]
@[simp] theorem fromNil_d (a:ZMod 5) : fromNil a dNil=betaB a-constant a a :=
  radicalMap_generator _ _ _ _ _

/-- The entire special base algebra is F₅[h,d]/(h⁸,d⁵), including its
nilpotents; this identifies the order's special base scheme rather than
only its reduced point. -/
def closedFibreEquiv (a:ZMod 5) : BinaryRing a≃+*Nil40 :=
  RingEquiv.ofRingHom (toNil a) (fromNil a) (by
    apply radical_ext
    · intro u
      have e : ((toNil a).comp (fromNil a)).comp (inclusion 5 (0:Nil8))=
          (RingHom.id Nil40).comp (inclusion 5 (0:Nil8)) := by
        apply radical_ext
        · intro x
          change toNil a (fromNil a (nilC x))=nilC x
          simp [constant]
        · change toNil a (fromNil a hNil)=hNil
          simp
      exact DFunLike.congr_fun e u
    · change toNil a (fromNil a dNil)=dNil
      simp [betaB,constant]) (by
    apply binary_ext
    · intro x; simp [constant]
    · simp [zetaB,zetaK,eta_square]
    · simp [betaB]
    · simp)

#print axioms closedFibreEquiv
end
end BealCM.FiveFibre.IntegralTower
