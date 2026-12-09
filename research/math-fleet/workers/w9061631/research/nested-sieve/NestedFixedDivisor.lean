import NestedSieveWheel
import Mathlib.NumberTheory.Divisors

/-! Exact local obstruction of a single fixed divisor in the first registered
universal condition. The divisor can be composite. -/

namespace SierpinskiNestedSieve

def fixedWitness (n m : ℕ) : Prop :=
  ∃ u : ℕ, 0 < u ∧ m ∣ u*n+1 ∧ 5*u ∣ m+1

noncomputable def allFixedResidues (m T : ℕ) : Finset (ZMod m) :=
  T.divisors.image (fun v : ℕ => -((5*v : ℕ) : ZMod m))

private theorem swapped_dvd {m u v n : ℕ} (conductor : m+1 = 5*u*v) :
    m ∣ u*n+1 ↔ m ∣ n+5*v := by
  constructor
  · intro divides
    have combined := dvd_mul_of_dvd_right divides (5*v)
    have identity : 5*v*(u*n+1) = (n+5*v)+m*n := by
      calc
        _ = (5*u*v)*n+5*v := by ring
        _ = (n+5*v)+m*n := by rw [← conductor]; ring
    rw [identity] at combined
    exact (Nat.dvd_add_iff_left (show m ∣ m*n from ⟨n,rfl⟩)).mpr combined
  · intro divides
    have combined := dvd_mul_of_dvd_right divides u
    have identity : u*(n+5*v) = (u*n+1)+m := by
      calc
        _ = u*n+5*u*v := by ring
        _ = (u*n+1)+m := by rw [← conductor]; omega
    rw [identity] at combined
    exact (Nat.dvd_add_iff_left (dvd_refl m)).mpr combined

/-- The excluded classes are exactly the failures witnessed by this specific
value of the registered divisor. -/
theorem fixedWitness_iff {m T n : ℕ} (conductor : m+1 = 5*T) :
    fixedWitness n m ↔ (n : ZMod m) ∈ allFixedResidues m T := by
  classical
  have tPos : 0 < T := by omega
  constructor
  · rintro ⟨u,_,divides,⟨v,eqn⟩⟩
    have factor : T = u*v := by rw [Nat.mul_assoc] at eqn; omega
    have mem : v ∈ T.divisors := Nat.mem_divisors.mpr
      ⟨⟨u,by rw [factor,Nat.mul_comm]⟩,tPos.ne'⟩
    have zero := (ZMod.natCast_eq_zero_iff (n+5*v) m).mpr ((swapped_dvd eqn).mp divides)
    have hzero : (n : ZMod m) + ((5*v : ℕ) : ZMod m) = 0 := by
      simpa only [Nat.cast_add] using zero
    apply Finset.mem_image.mpr
    refine ⟨v,mem,?_⟩
    calc
      -((5*v : ℕ) : ZMod m) = (0 : ZMod m) - ((5*v : ℕ) : ZMod m) := (zero_sub _).symm
      _ = ((n : ZMod m)+((5*v : ℕ) : ZMod m)) - ((5*v : ℕ) : ZMod m) := by rw [hzero]
      _ = (n : ZMod m) := add_sub_cancel_right _ _
  · intro belongs
    obtain ⟨v,mem,same⟩ := Finset.mem_image.mp belongs
    obtain ⟨u,factor⟩ := (Nat.mem_divisors.mp mem).1
    have uPos : 0 < u := by
      by_contra! zero
      have : u=0 := by omega
      simp [this] at factor
      omega
    have eqn : m+1 = 5*u*v := by rw [conductor,factor]; ring
    have cast : ((n+5*v : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_add,←same]
      exact neg_add_cancel _
    exact ⟨u,uPos,(swapped_dvd eqn).mpr ((ZMod.natCast_eq_zero_iff _ _).mp cast),v,eqn⟩

private theorem reduced {m T v : ℕ} (conductor : m+1=5*T) (pos : 0<v) (small : v≤T) :
    (5*v)%m = if v=T then 1 else 5*v := by
  split
  next eqn =>
    rw [eqn,←conductor,Nat.add_mod]
    have large : 1 < m := by omega
    simp only [Nat.mod_self,Nat.zero_add,Nat.mod_eq_of_lt large]
  next ne =>
    have less : 5*v < m := by omega
    exact Nat.mod_eq_of_lt less

theorem allFixedResidues_card {m T : ℕ} (conductor : m+1 = 5*T) :
    (allFixedResidues m T).card = T.divisors.card := by
  classical
  unfold allFixedResidues
  apply Finset.card_image_of_injOn
  intro a ha b hb same
  have sameCast : ((5*a : ℕ) : ZMod m) = ((5*b : ℕ) : ZMod m) := neg_inj.mp same
  have eqn := (ZMod.natCast_eq_natCast_iff' _ _ m).mp sameCast
  have ap := Nat.pos_of_mem_divisors ha
  have bp := Nat.pos_of_mem_divisors hb
  have tp : 0<T := by omega
  have haT := Nat.le_of_dvd tp (Nat.mem_divisors.mp ha).1
  have hbT := Nat.le_of_dvd tp (Nat.mem_divisors.mp hb).1
  rw [reduced conductor ap haT,reduced conductor bp hbT] at eqn
  split_ifs at eqn <;> omega

noncomputable def fixedWheel (m T : ℕ) (conductor : m+1 = 5*T) : Wheel m := by
  classical
  letI : NeZero m := ⟨by omega⟩
  refine ⟨(allFixedResidues m T)ᶜ, ?_⟩
  intro n free_n
  apply Finset.mem_compl.mpr
  intro excluded
  obtain ⟨u,upos,divides,bad⟩ := (fixedWitness_iff conductor).mpr excluded
  exact free_n u m upos (by omega) divides bad

theorem fixedWheel_card {m T : ℕ} (conductor : m+1 = 5*T) :
    (fixedWheel m T conductor).classes.card = m - T.divisors.card := by
  classical
  letI : NeZero m := ⟨by omega⟩
  simp only [fixedWheel,Finset.card_compl,ZMod.card,allFixedResidues_card conductor]

end SierpinskiNestedSieve
