import DiagonalLocalMaximum
import CentralSign

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup

namespace CayleyGrowth.AntidiagonalLocalShape

open OMA.S_mo_515077
open CayleyGrowth.RegisteredTwisted
open CayleyGrowth.DiagonalLocalMaximum

def antidiagonal {n : Nat} (u : ZMod n) (hu : u*u = -1) : SL(2, ZMod n) :=
  ⟨!![0,u;u,0], by simp [Matrix.det_fin_two_of, hu]⟩

def AtDepth {n : Nat} (g : SL(2, ZMod n)) (d : Nat) : Prop :=
  HasWordOfLength n g d ∧ ∀ e, HasWordOfLength n g e → d ≤ e

private theorem letter {n : Nat} {a : SL(2, ZMod n)} :
    a ∈ generators n ↔ a = rotation n ∨ a = (rotation n)⁻¹ ∨
      a = translation n ∨ a = (translation n)⁻¹ := by
  simp only [generators, rotation, translation, Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem inv_letter {n : Nat} {a : SL(2, ZMod n)} (ha : a ∈ generators n) :
    a⁻¹ ∈ generators n := by
  rw [letter] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl <;> simp

private theorem inv_word {n d : Nat} {g : SL(2, ZMod n)} (h : HasWordOfLength n g d) :
    HasWordOfLength n g⁻¹ d := by
  obtain ⟨w,hw,letters,rfl⟩ := h
  have prod (v : List (SL(2,ZMod n))) : (v.map Inv.inv).reverse.prod = v.prod⁻¹ := by
    induction v with
    | nil => simp
    | cons a v ih => simp [List.reverse_cons, List.prod_append, ih]
  refine ⟨(w.map Inv.inv).reverse,by simpa using hw,?_,prod w⟩
  intro a ha
  have ha' : a ∈ w.map Inv.inv := by simpa using ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha'
  exact inv_letter (letters b hb)

private theorem extend {n d : Nat} {x a : SL(2,ZMod n)}
    (h : HasWordOfLength n x d) (ha : a ∈ generators n) :
    HasWordOfLength n (x*a) (d+1) := by
  obtain ⟨w,hw,letters,rfl⟩ := h
  refine ⟨w++[a],by simp [hw],?_,by simp [List.prod_append]⟩
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact letters b hb
  · have eq : b = a := by simpa using hb
    simpa only [eq] using ha

private theorem split_last {G : Type*} (w : List G) :
    w = [] ∨ ∃ v a, w = v ++ [a] := by
  induction w with
  | nil => exact Or.inl rfl
  | cons a w ih =>
    rcases ih with rfl | ⟨v,b,rfl⟩
    · exact Or.inr ⟨[],a,rfl⟩
    · exact Or.inr ⟨a::v,b,rfl⟩

private theorem last_predecessor {n d : Nat} {y : SL(2,ZMod n)}
    (hne : y ≠ 1) (witness : HasWordOfLength n y d) :
    ∃ a ∈ generators n, ∃ j, d=j+1 ∧ HasWordOfLength n (y*a⁻¹) j := by
  obtain ⟨w,hw,letters,product⟩ := witness
  rcases split_last w with rfl | ⟨p,a,rfl⟩
  · exact False.elim (hne (by simpa using product.symm))
  · have hprod : p.prod*a=y := by simpa [List.prod_append] using product
    refine ⟨a,letters a (by simp),p.length,by simpa using hw.symm,?_⟩
    refine ⟨p,rfl,fun b hb => letters b (List.mem_append_left _ hb),?_⟩
    rw [←hprod]
    group

/-- If both possible final rotations would raise the distance and the two
translation neighbours have identical attainable lengths, both translations
are strict predecessors of the original word endpoint. -/
theorem translations_of_rotation_excluded {n d : Nat} {y : SL(2,ZMod n)}
    (hy : y ≠ 1) (at_y : AtDepth y d)
    (rot : ∀ e, HasWordOfLength n (y*rotation n) e → d < e)
    (rot_inv : ∀ e, HasWordOfLength n (y*(rotation n)⁻¹) e → d < e)
    (mirror : ∀ e, HasWordOfLength n (y*translation n) e ↔
      HasWordOfLength n (y*(translation n)⁻¹) e) :
    ∃ j, d=j+1 ∧ AtDepth (y*translation n) j ∧ AtDepth (y*(translation n)⁻¹) j := by
  obtain ⟨a,ha,j,hd,step⟩ := last_predecessor hy at_y.1
  have ht : translation n ∈ generators n := letter.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have left : HasWordOfLength n (y*translation n) j := by
    rcases letter.mp ha with rfl | rfl | rfl | rfl
    · have bad := rot_inv j step
      omega
    · have bad := rot j (by simpa only [inv_inv] using step)
      omega
    · exact (mirror j).mpr step
    · simpa only [inv_inv] using step
  have lower (e : Nat) (w : HasWordOfLength n (y*translation n) e) : j ≤ e := by
    have back := extend w (inv_letter ht)
    have small := at_y.2 (e+1) (by simpa [mul_assoc] using back)
    omega
  exact ⟨j,hd,⟨left,lower⟩,⟨(mirror j).mp left,fun e w => lower e ((mirror e).mpr w)⟩⟩

private theorem rot_matrix (n : Nat) : (rotation n).val = !![0,-1;1,0] := by
  change (Int.castRingHom (ZMod n)).mapMatrix (!![0,-1;1,0] : Matrix (Fin 2) (Fin 2) ℤ) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]

private theorem trans_matrix (n : Nat) : (translation n).val = !![1,1;0,1] := by
  change (Int.castRingHom (ZMod n)).mapMatrix (!![1,1;0,1] : Matrix (Fin 2) (Fin 2) ℤ) = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]

set_option maxHeartbeats 2000000 in
private theorem matrix_action {n : Nat} (u : ZMod n) (hu : u*u = -1) :
    let x := diagonal u hu
    let y := antidiagonal u hu
    x*rotation n*x⁻¹ = (rotation n)⁻¹ ∧
    x*translation n*x⁻¹ = (translation n)⁻¹ ∧
    x*y*x⁻¹ = -y ∧ y*rotation n = x ∧ y*(rotation n)⁻¹ = x⁻¹ ∧
    (y*translation n).val 1 0 = u ∧ (y*(translation n)⁻¹).val 1 0 = u := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    first
    | apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [coe_mul, coe_inv, diagonal, antidiagonal, rot_matrix, trans_matrix,
          Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, hu]
    | simp [coe_mul, coe_inv, antidiagonal, trans_matrix, Matrix.adjugate_fin_two_of,
        Matrix.mul_fin_two]

private theorem outside_translation {n : Nat} {g : SL(2, ZMod n)}
    (lower : g.val 1 0 ≠ 0) : g ∉ Subgroup.zpowers (translation n) := by
  intro inside
  have commute : g*translation n=translation n*g := by
    obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp inside
    exact (Commute.refl (translation n)).zpow_left k
  have e := congrArg (fun z : SL(2,ZMod n) => z.val 0 0) commute
  apply lower
  simpa [coe_mul, trans_matrix, Matrix.mul_fin_two] using e.symm

private theorem neg_iff {n e : Nat} {g : SL(2,ZMod n)} (hg : g.val 1 0 ≠ 0) :
    HasWordOfLength n (-g) e ↔ HasWordOfLength n g e := by
  constructor
  · intro h
    have hneg : (-g).val 1 0 ≠ 0 := by simpa using hg
    simpa only [neg_neg] using CayleyGrowth.CentralSign.neg_word_of_not_translation
      (outside_translation hneg) h
  · exact CayleyGrowth.CentralSign.neg_word_of_not_translation (outside_translation hg)

/-- For every square root of minus one in every modulus greater than two,
the two rotation neighbours of the antidiagonal lie one sphere farther out
and its two translations lie one sphere closer in the original marking. -/
theorem antidiagonal_shape {n r : Nat} (hn : 2 < n) (u : ZMod n) (hu : u*u = -1)
    (dx : AtDepth (diagonal u hu) (r+1)) :
    let y := antidiagonal u hu
    AtDepth y r ∧ AtDepth (y*rotation n) (r+1) ∧ AtDepth (y*(rotation n)⁻¹) (r+1) ∧
    ∃ j, r=j+1 ∧ AtDepth (y*translation n) j ∧ AtDepth (y*(translation n)⁻¹) j := by
  let x := diagonal u hu
  let y := antidiagonal u hu
  change AtDepth y r ∧ AtDepth (y*rotation n) (r+1) ∧ AtDepth (y*(rotation n)⁻¹) (r+1) ∧ _
  haveI : Fact (1 < n) := ⟨by omega⟩
  have u0 : u ≠ 0 := by
    intro h
    have zero : (1 : ZMod n)=0 := neg_eq_zero.mp (by simpa [h] using hu.symm)
    exact one_ne_zero zero
  obtain ⟨rs,ts,conj_y,yr,yri,lowplus,lowminus⟩ := matrix_action u hu
  change x*rotation n*x⁻¹=(rotation n)⁻¹ at rs
  change x*translation n*x⁻¹=(translation n)⁻¹ at ts
  change x*y*x⁻¹=-y at conj_y
  change y*rotation n=x at yr
  change y*(rotation n)⁻¹=x⁻¹ at yri
  have sri : (rotation n)⁻¹ ∈ generators n := letter.mpr (Or.inr (Or.inl rfl))
  obtain ⟨j,hj,hjword,hjmin⟩ := four_neighbours hn u hu dx.1 dx.2 _ sri
  have hxr : x*(rotation n)⁻¹=y := by rw [←yr]; group
  have je : j=r := by omega
  have dy : AtDepth y r := by
    change HasWordOfLength n y r ∧ _
    simpa only [←hxr,←je] using And.intro hjword hjmin
  have dplus : AtDepth (y*rotation n) (r+1) := by rw [yr]; exact dx
  have dinv : AtDepth x⁻¹ (r+1) := by
    refine ⟨inv_word dx.1,?_⟩
    intro e he
    exact dx.2 e (by simpa only [inv_inv] using inv_word he)
  have dminus : AtDepth (y*(rotation n)⁻¹) (r+1) := by rw [yri]; exact dinv
  have closed (z : SL(2,ZMod n)) (hz : z ∈ generators n) : x*z*x⁻¹ ∈ generators n := by
    have on_inv (b : SL(2,ZMod n)) (fl : x*b*x⁻¹=b⁻¹) : x*b⁻¹*x⁻¹=b := by
      calc
        _ = (x*b*x⁻¹)⁻¹ := by group
        _ = _ := by rw [fl,inv_inv]
    rcases letter.mp hz with rfl | rfl | rfl | rfl
    · rw [rs]; exact sri
    · rw [on_inv _ rs]; exact letter.mpr (Or.inl rfl)
    · rw [ts]; exact letter.mpr (Or.inr (Or.inr (Or.inr rfl)))
    · rw [on_inv _ ts]; exact letter.mpr (Or.inr (Or.inr (Or.inl rfl)))
  have mirror (e : Nat) : HasWordOfLength n (y*translation n) e ↔
      HasWordOfLength n (y*(translation n)⁻¹) e := by
    have fl : x*(translation n)⁻¹*x⁻¹=translation n := by
      calc
        _ = (x*translation n*x⁻¹)⁻¹ := by group
        _ = _ := by rw [ts,inv_inv]
    have transport (a b : SL(2,ZMod n)) (hab : x*a*x⁻¹=b) (hb : (y*b).val 1 0 ≠ 0)
        (h : HasWordOfLength n (y*a) e) : HasWordOfLength n (y*b) e := by
      have w := CayleyGrowth.TwistedWords.conjugate_spelling (z:=x)
        (A:=fun v => v ∈ generators n) closed h
      have eq : x*(y*a)*x⁻¹=-(y*b) := by
        calc
          _ = (x*y*x⁻¹)*(x*a*x⁻¹) := by group
          _ = _ := by rw [conj_y,hab,neg_mul]
      apply (neg_iff hb).mp
      simpa only [←eq] using w
    exact ⟨transport _ _ ts (by simpa only [lowminus] using u0),
      transport _ _ fl (by simpa only [lowplus] using u0)⟩
  have not_one : y ≠ 1 := by
    intro e
    have lc := congrArg (fun z : SL(2,ZMod n) => z.val 1 0) e
    apply u0
    simpa [y,antidiagonal] using lc
  exact ⟨dy,dplus,dminus,translations_of_rotation_excluded not_one dy
    (fun e h => by have := dplus.2 e h; omega)
    (fun e h => by have := dminus.2 e h; omega) mirror⟩

end CayleyGrowth.AntidiagonalLocalShape

#print axioms CayleyGrowth.AntidiagonalLocalShape.translations_of_rotation_excluded

#print axioms CayleyGrowth.AntidiagonalLocalShape.antidiagonal_shape
