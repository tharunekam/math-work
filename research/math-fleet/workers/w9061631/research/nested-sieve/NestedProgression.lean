import NestedFixedDivisor
import Mathlib.Algebra.Group.Units.Equiv

/-! Exact trace of the first fixed-divisor exclusions on an arithmetic
progression n=C*k+1. Write C=g*a and m=g*N with coprime a and N; the
surviving local exclusions are indexed without multiplicity. -/

namespace SierpinskiNestedSieve

def progressionIndices (T g : ℕ) : Finset ℕ :=
  T.divisors.filter (fun v => g ∣ 1+5*v)

noncomputable def progressionClass {N : ℕ} (a g v : ℕ) (cop : a.Coprime N) : ZMod N :=
  let u := ZMod.unitOfCoprime a cop
  (↑(u⁻¹) : ZMod N) * -(((1+5*v)/g : ℕ) : ZMod N)

noncomputable def progressionClasses {N : ℕ} (a T g : ℕ) (cop : a.Coprime N) :
    Finset (ZMod N) :=
  (progressionIndices T g).image (fun v => progressionClass a g v cop)

private theorem eq_neg_iff_sum {R : Type*} [AddGroup R] (a b : R) :
    a = -b ↔ a+b=0 := by
  constructor
  · rintro rfl
    exact neg_add_cancel _
  · intro h
    calc
      a = (a+b)-b := (add_sub_cancel_right _ _).symm
      _ = -b := by rw [h,zero_sub]

private theorem nat_root {n m v : ℕ} :
    (n : ZMod m) = -((5*v : ℕ) : ZMod m) ↔ m ∣ n+5*v := by
  rw [eq_neg_iff_sum,← ZMod.natCast_eq_zero_iff, Nat.cast_add]

private theorem unit_root {R : Type*} [Ring R] (u : Rˣ) (k d : R) :
    k = (↑(u⁻¹) : R)*(-d) ↔ (u:R)*k+d=0 := by
  constructor
  · intro h
    rw [h,u.mul_inv_cancel_left,neg_add_cancel]
  · intro zero
    have eqn := (eq_neg_iff_sum ((u:R)*k) d).mpr zero
    calc
      k = (↑(u⁻¹) : R)*((u:R)*k) := (u.inv_mul_cancel_left _).symm
      _ = (↑(u⁻¹) : R)*(-d) := by rw [eqn]

private theorem progression_class_iff {N a g k v : ℕ} (gpos : 0<g)
    (cop : a.Coprime N) (compatible : g ∣ 1+5*v) :
    (k : ZMod N) = progressionClass a g v cop ↔
      g*N ∣ (g*a)*k+1+5*v := by
  let d := (1+5*v)/g
  have factor : g*d = 1+5*v := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel compatible
  have identity : (g*a)*k+1+5*v = g*(a*k+d) := by
    rw [Nat.mul_add,factor]
    ring
  rw [identity,mul_dvd_mul_iff_left gpos.ne']
  change ((k : ZMod N) = (↑((ZMod.unitOfCoprime a cop)⁻¹) : ZMod N)*(-(d : ZMod N))) ↔ _
  rw [unit_root, ZMod.coe_unitOfCoprime,← ZMod.natCast_eq_zero_iff, Nat.cast_add,Nat.cast_mul]

private theorem compat_of_solution {g N a k v : ℕ}
    (divides : g*N ∣ (g*a)*k+1+5*v) : g ∣ 1+5*v := by
  have all : g ∣ (g*a)*k+(1+5*v) := by
    rw [← Nat.add_assoc]
    exact dvd_trans (show g ∣ g*N from ⟨N,rfl⟩) divides
  exact (Nat.dvd_add_iff_right (show g ∣ (g*a)*k from ⟨a*k,by ring⟩)).mpr all

/-- Exactly the compatible local divisor classes occur on the progression. -/
theorem fixedWitness_progression_iff {g N a T k : ℕ}
    (gpos : 0<g) (cop : a.Coprime N) (conductor : g*N+1=5*T) :
    fixedWitness ((g*a)*k+1) (g*N) ↔ (k : ZMod N) ∈ progressionClasses a T g cop := by
  classical
  rw [fixedWitness_iff conductor]
  constructor
  · intro blocked
    obtain ⟨v,hv,eqn⟩ := Finset.mem_image.mp blocked
    have divisibility := nat_root.mp eqn.symm
    have compatible := compat_of_solution divisibility
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,compatible⟩,
      ((progression_class_iff gpos cop compatible).mpr divisibility).symm⟩
  · intro blocked
    obtain ⟨v,hv,eqn⟩ := Finset.mem_image.mp blocked
    obtain ⟨member,compatible⟩ := Finset.mem_filter.mp hv
    have divisibility := (progression_class_iff gpos cop compatible).mp eqn.symm
    exact Finset.mem_image.mpr ⟨v,member,(nat_root.mpr divisibility).symm⟩

/-- Distinct compatible divisors yield distinct k classes, even when m and C
are not coprime. -/
theorem progressionClasses_card {g N a T : ℕ} [NeZero N]
    (gpos : 0<g) (cop : a.Coprime N) (conductor : g*N+1=5*T) :
    (progressionClasses a T g cop).card = (progressionIndices T g).card := by
  classical
  have original : Set.InjOn (fun v : ℕ => -((5*v : ℕ) : ZMod (g*N))) (↑T.divisors) :=
    Finset.injOn_of_card_image_eq (allFixedResidues_card conductor)
  apply Finset.card_image_of_injOn
  intro r hr s hs equal
  obtain ⟨rmem,rc⟩ := Finset.mem_filter.mp hr
  obtain ⟨smem,sc⟩ := Finset.mem_filter.mp hs
  let k := (progressionClass a g r cop).val
  have kr : (k : ZMod N) = progressionClass a g r cop := ZMod.natCast_zmod_val _
  have ks : (k : ZMod N) = progressionClass a g s cop := kr.trans equal
  have ar := nat_root.mpr ((progression_class_iff gpos cop rc).mp kr)
  have as' := nat_root.mpr ((progression_class_iff gpos cop sc).mp ks)
  exact original rmem smem (ar.symm.trans as')

/-- The actual base 278460 normalized by the full gcd with the modulus. -/
noncomputable def registeredProgressionClasses (m T : ℕ) : Finset (ZMod (m / Nat.gcd 278460 m)) :=
  progressionClasses (278460 / Nat.gcd 278460 m) T (Nat.gcd 278460 m)
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left m (by decide)))

theorem registeredProgression_iff {m T k : ℕ} (conductor : m+1=5*T) :
    fixedWitness (278460*k+1) m ↔
      (k : ZMod (m / Nat.gcd 278460 m)) ∈ registeredProgressionClasses m T := by
  let g := Nat.gcd 278460 m
  have gp : 0<g := Nat.gcd_pos_of_pos_left m (by decide)
  have simpleA : g*(278460/g)=278460 := Nat.mul_div_cancel' (Nat.gcd_dvd_left 278460 m)
  have simpleM : g*(m/g)=m := Nat.mul_div_cancel' (Nat.gcd_dvd_right 278460 m)
  have con : g*(m/g)+1=5*T := by rw [simpleM,conductor]
  have root := fixedWitness_progression_iff (k:=k) gp (Nat.coprime_div_gcd_div_gcd gp) con
  rw [simpleA,simpleM] at root
  exact root

theorem registeredProgression_card {m T : ℕ} (conductor : m+1=5*T) :
    (registeredProgressionClasses m T).card = (progressionIndices T (Nat.gcd 278460 m)).card := by
  let g := Nat.gcd 278460 m
  have gp : 0<g := Nat.gcd_pos_of_pos_left m (by decide)
  have mp : 0 < m := by omega
  letI : NeZero (m/g) := ⟨(Nat.div_gcd_pos_of_pos_right 278460 mp).ne'⟩
  have con : g*(m/g)+1=5*T := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right 278460 m),conductor]
  exact progressionClasses_card gp (Nat.coprime_div_gcd_div_gcd gp) con

end SierpinskiNestedSieve
