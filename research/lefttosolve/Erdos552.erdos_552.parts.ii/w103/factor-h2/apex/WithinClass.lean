import PrimePartialLabels

/-! In a single odd fiber, translate a reflection-stable even set to an arbitrary center. -/
namespace Ramsey552.WithinClass

/-- A matching of k distinct coordinates in the same class of the polarity relation. -/
structure Matching {t : Nat} (j : Fin t) (p k : Nat) where
  chosen : Fin k → Fin p
  flip : Fin k → Fin k
  injective : ∀ i h, chosen i = chosen h → i = h
  twice : ∀ i, flip (flip i) = i
  noFixed : ∀ i, flip i ≠ i
  block : ∀ i, PrimeFiber.Block (j, chosen i) (j, chosen (flip i))

private def shift (p : Nat) (z : Int) : Int :=
  if z % 2 = 0 then (z + 1 + p) / 2 else (z + 1) / 2

private theorem shiftLaw {p : Nat} (odd : p % 2 = 1) (z : Int) :
    (p : Int) ∣ shift p z + shift p z - z - 1 := by
  have oddInt : (p : Int) % 2 = 1 := by omega
  by_cases parity : z % 2 = 0
  · exact ⟨1,by simp only [shift,if_pos parity,Int.mul_one]; omega⟩
  · exact ⟨0,by simp only [shift,if_neg parity,Int.mul_zero]; omega⟩

private def translated {p : Nat} (pos : 0 < p) (d : Int) (x : Fin p) : Fin p :=
  PrimeFiber.residue pos (d + x.val)

private theorem translatedLaw {p : Nat} (pos : 0 < p) (d : Int) (x : Fin p) :
    (p : Int) ∣ ((translated pos d x).val : Int) - (d + x.val) := by
  have value : ((translated pos d x).val : Int) = (d + x.val) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [value]
  exact Int.dvd_emod_sub_self

private theorem translatedInjective {p : Nat} (pos : 0 < p) (d : Int) {x y : Fin p}
    (eq : translated pos d x = translated pos d y) : x = y := by
  have values := congrArg Fin.val eq
  obtain ⟨a,ha⟩ := translatedLaw pos d x
  obtain ⟨b,hb⟩ := translatedLaw pos d y
  have dvd : (p : Int) ∣ (x.val : Int) - y.val := by
    refine ⟨b-a,?_⟩
    rw [Int.mul_sub]; omega
  have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd dvd)
  have hx := x.isLt
  have hy := y.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at same
  exact Fin.ext (by omega)

/-- Every even k up to p−1 is the size of a matching in any single odd-polarity fiber. -/
def matching {t p k : Nat} (j : Fin t) (odd : p % 2 = 1) (even : k % 2 = 0)
    (room : k ≤ p - 1) : Matching j p k := by
  have pos : 0 < p := by omega
  have enough : k ≤ p := by omega
  let z : Int := (j.val : Int) * j.val
  let d := shift p z
  let point := PrimePartialLabels.embed enough
  refine ⟨fun i => translated pos d (point i),PrimePartialLabels.reflect,?_,
    PrimePartialLabels.reflect_twice,?_,?_⟩
  · intro i h eq
    exact PrimePartialLabels.injective enough i h (translatedInjective pos d eq)
  · intro i fix
    have value := congrArg Fin.val fix
    have hi := i.isLt
    dsimp only [PrimePartialLabels.reflect] at value
    omega
  · intro i
    have sum := PrimePartialLabels.sum_reflect enough odd i
    change (point i).val + (point (PrimePartialLabels.reflect i)).val + 1 = p at sum
    obtain ⟨u,hu⟩ := translatedLaw pos d (point i)
    obtain ⟨v,hv⟩ := translatedLaw pos d (point (PrimePartialLabels.reflect i))
    obtain ⟨w,hw⟩ := shiftLaw odd z
    change d+d-z-1 = (p : Int)*w at hw
    change (p : Int) ∣ ((translated pos d (point i)).val : Int) +
      (translated pos d (point (PrimePartialLabels.reflect i))).val - z
    refine ⟨u+v+w+1,?_⟩
    rw [Int.mul_add,Int.mul_add,Int.mul_add,Int.mul_one]
    omega

#print axioms matching
end Ramsey552.WithinClass
