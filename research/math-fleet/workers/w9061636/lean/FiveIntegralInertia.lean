import FiveIntegralTowerBase

namespace BealCM.FiveFibre.IntegralTower
noncomputable section
variable {R : Type*} [CommRing R] (a : R)

abbrev KummerRing := Radical 5 (baseMap R a)
abbrev cycloMap := inclusion 5 (baseMap R a)
abbrev beta := generator 5 (baseMap R a)
abbrev zetaK := cycloMap a (zeta R)

@[simp] theorem zetaK_fifth : (zetaK a)^5=1 := by rw [zetaK,←map_pow,zeta_fifth,map_one]
@[simp] theorem beta_fifth : (beta a)^5=cycloMap a (baseMap R a) := generator_pow _ _

def branchWild : KummerRing a→+*KummerRing a :=
  radicalMap 5 (baseMap R a) (cycloMap a) (zetaK a*beta a) (by rw [mul_pow,zetaK_fifth,one_mul,beta_fifth])

def branchTame : KummerRing a→+*KummerRing a :=
  radicalMap 5 (baseMap R a) ((cycloMap a).comp (conjugation R)) (beta a) (by simp)

@[simp] theorem wild_cyclo (x : Cyclo R) : branchWild a (cycloMap a x)=cycloMap a x :=
  radicalMap_inclusion _ _ _ _ _ _
@[simp] theorem wild_beta : branchWild a (beta a)=zetaK a*beta a := radicalMap_generator _ _ _ _ _
@[simp] theorem tame_cyclo (x : Cyclo R) : branchTame a (cycloMap a x)=cycloMap a (conjugation R x) :=
  radicalMap_inclusion _ _ _ _ _ _
@[simp] theorem tame_beta : branchTame a (beta a)=beta a := radicalMap_generator _ _ _ _ _
@[simp] theorem wild_zeta : branchWild a (zetaK a)=zetaK a := wild_cyclo _ _
@[simp] theorem tame_zeta : branchTame a (zetaK a)=(zetaK a)^4 := by simp [zetaK]

abbrev BinaryRing := Radical 2 (zetaK a-1)
abbrev kummerMap := inclusion 2 (zetaK a-1)
abbrev eta := generator 2 (zetaK a-1)
abbrev zetaB := kummerMap a (zetaK a)
abbrev betaB := kummerMap a (beta a)
abbrev constant (x : R) := kummerMap a (cycloMap a (baseMap R x))

@[simp] theorem eta_square : (eta a)^2=zetaB a-1 := by rw [eta,generator_pow,map_sub,map_one]; rfl
@[simp] theorem zetaB_fifth : (zetaB a)^5=1 := by rw [zetaB,←map_pow,zetaK_fifth,map_one]
@[simp] theorem constant_neg_one (i : R) (hi : i^2= -1) : (constant a i)^2= -1 := by
  simp only [constant,←map_pow,hi,map_neg,map_one]

def binaryWild : BinaryRing a→+*BinaryRing a :=
  radicalMap 2 (zetaK a-1) ((kummerMap a).comp (branchWild a)) (eta a) (by simp [zetaB])

def binaryTame (i : R) (hi : i^2= -1) : BinaryRing a→+*BinaryRing a :=
  radicalMap 2 (zetaK a-1) ((kummerMap a).comp (branchTame a)) (constant a i*(zetaB a)^2*eta a)
    (by have hh := (square_root_cyclotomic_lift (zetaB a) (eta a) (constant a i)
            (zetaB_fifth a) (eta_square a) (constant_neg_one a i hi)).1
        simpa [zetaB] using hh)

@[simp] theorem binaryWild_kummer (x : KummerRing a) : binaryWild a (kummerMap a x)=kummerMap a (branchWild a x) :=
  radicalMap_inclusion _ _ _ _ _ _
@[simp] theorem binaryTame_kummer (i : R) (hi : i^2= -1) (x : KummerRing a) :
    binaryTame a i hi (kummerMap a x)=kummerMap a (branchTame a x) := radicalMap_inclusion _ _ _ _ _ _
@[simp] theorem binaryWild_eta : binaryWild a (eta a)=eta a := radicalMap_generator _ _ _ _ _
@[simp] theorem binaryTame_eta (i : R) (hi : i^2= -1) :
    binaryTame a i hi (eta a)=constant a i*(zetaB a)^2*eta a := radicalMap_generator _ _ _ _ _

@[simp] theorem binaryWild_zeta : binaryWild a (zetaB a)=zetaB a := by
  change binaryWild a (kummerMap a (zetaK a))=_
  rw [binaryWild_kummer,wild_zeta]
@[simp] theorem binaryTame_zeta (i : R) (hi : i^2= -1) : binaryTame a i hi (zetaB a)=(zetaB a)^4 := by
  change binaryTame a i hi (kummerMap a (zetaK a))=_
  rw [binaryTame_kummer,tame_zeta,map_pow]
@[simp] theorem binaryWild_beta : binaryWild a (betaB a)=zetaB a*betaB a := by
  change binaryWild a (kummerMap a (beta a))=_
  rw [binaryWild_kummer,wild_beta,map_mul]
@[simp] theorem binaryTame_beta (i : R) (hi : i^2= -1) : binaryTame a i hi (betaB a)=betaB a := by
  change binaryTame a i hi (kummerMap a (beta a))=_
  rw [binaryTame_kummer,tame_beta]
@[simp] theorem binaryWild_constant (x : R) : binaryWild a (constant a x)=constant a x := by simp [constant]
@[simp] theorem binaryTame_constant (i x : R) (hi : i^2= -1) :
    binaryTame a i hi (constant a x)=constant a x := by simp [constant]

/-- Every geometric characteristic-five residue homomorphism of this explicit
integral ring kills η and ζ−1. No assertion about ramification or residue
degrees is needed to identify its inertia actions. -/
theorem geometric_residue {k : Type*} [Field k] [CharP k 5] (red : BinaryRing a→+*k) :
    red (zetaB a)=1 ∧ red (eta a)=0 := by
  have h := congrArg red (zetaB_fifth a)
  simp only [map_pow,map_one] at h
  have hz : (red (zetaB a)-1)^5=0 := by rw [sub_pow_char,h,one_pow,sub_self]
  have hζ := sub_eq_zero.mp (pow_eq_zero hz)
  have e := congrArg red (eta_square a)
  simp only [map_pow,map_sub,map_one,hζ,sub_self] at e
  exact ⟨hζ,pow_eq_zero e⟩

theorem binary_ext {S : Type*} [CommRing S] {f g : BinaryRing a→+*S}
    (base : ∀x, f (constant a x)=g (constant a x)) (hz : f (zetaB a)=g (zetaB a))
    (hb : f (betaB a)=g (betaB a)) (he : f (eta a)=g (eta a)) : f=g := by
  apply radical_ext (root:=he)
  intro x
  have kEq : f.comp (kummerMap a)=g.comp (kummerMap a) := by
    apply radical_ext (root:=hb)
    intro y
    have cEq : (f.comp (kummerMap a)).comp (cycloMap a)=(g.comp (kummerMap a)).comp (cycloMap a) := by
      exact AdjoinRoot.ringHom_ext (RingHom.ext base) hz
    exact DFunLike.congr_fun cEq y
  exact DFunLike.congr_fun kEq x

theorem residue_inertia {k : Type*} [Field k] [CharP k 5] (red : BinaryRing a→+*k)
    (i : R) (hi : i^2= -1) :
    red.comp (binaryWild a)=red ∧ red.comp (binaryTame a i hi)=red := by
  obtain ⟨hz,he⟩ := geometric_residue a red
  constructor
  · apply binary_ext <;> simp [hz,he]
  · apply binary_ext <;> simp [hz,he]

#print axioms geometric_residue
#print axioms residue_inertia
end
end BealCM.FiveFibre.IntegralTower
