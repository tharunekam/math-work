import WithinClass

/-! An explicitly marked polarity edge joins the distinguished vertices of consecutive fibers. -/
namespace Ramsey552.MarkedWithinClass

private def half (p : Nat) (z : Int) : Int :=
  if z % 2 = 0 then z / 2 else (z + p) / 2

private theorem halfLaw {p : Nat} (odd : p % 2 = 1) (z : Int) :
    (p : Int) ∣ 2 * half p z - z := by
  have oddInt : (p : Int) % 2 = 1 := by omega
  by_cases even : z % 2 = 0
  · exact ⟨0,by simp only [half,if_pos even,Int.mul_zero]; omega⟩
  · exact ⟨1,by simp only [half,if_neg even,Int.mul_one]; omega⟩

private def coord {p : Nat} (odd : p % 2 = 1) (z : Int) : Fin p :=
  PrimeFiber.residue (by omega) (half p (half p z))

private theorem coordLaw {p : Nat} (odd : p % 2 = 1) (z : Int) :
    (p : Int) ∣ 4 * ((coord odd z).val : Int) - z := by
  have value : ((coord odd z).val : Int) = (half p (half p z)) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  obtain ⟨a,ha⟩ := halfLaw odd z
  obtain ⟨b,hb⟩ := halfLaw odd (half p z)
  obtain ⟨c,hc⟩ := Int.dvd_emod_sub_self (x:=half p (half p z)) (m:=(p:Int))
  refine ⟨a + (b+b) + (c+c) + (c+c),?_⟩
  simp only [Int.mul_add]
  rw [value]; omega

private theorem cancelTwo {p : Nat} (odd : p % 2 = 1) {z : Int}
    (dvd : (p : Int) ∣ 2*z) : (p : Int) ∣ z := by
  obtain ⟨w,hw⟩ := dvd
  have oddInt : (p : Int) % 2 = 1 := by omega
  have h := congrArg (fun x : Int => x%2) hw
  change (2*z)%2=((p:Int)*w)%2 at h
  rw [Int.mul_emod (p:Int) w 2,oddInt,Int.one_mul] at h
  have div : w = w/2 + w/2 := by omega
  refine ⟨w/2,?_⟩
  have lifted := congrArg (fun x : Int => (p:Int)*x) div
  simp only [Int.mul_add] at lifted
  omega

private theorem cancelFour {p : Nat} (odd : p%2=1) {z : Int}
    (dvd : (p:Int) ∣ 4*z) : (p:Int) ∣ z := by
  apply cancelTwo odd
  apply cancelTwo odd
  rwa [show 2*(2*z)=4*z by omega]

private theorem boundedEq {p : Nat} (x y : Fin p)
    (dvd : (p:Int) ∣ (x.val:Int)-y.val) : x=y := by
  have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd dvd)
  have hx := x.isLt;have hy := y.isLt
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at same
  exact Fin.ext (by omega)

/-- Four times the marked coordinate is congruent to 2j²−1. -/
def mark {t p : Nat} (odd : p%2=1) (j : Fin t) : Fin p :=
  coord odd (2*((j.val:Int)*j.val)-1)

private def pick {p : Nat} (odd : p%2=1) (z : Int) (x : Fin p) : Fin p :=
  coord odd (2*z-1-2*x.val)

private theorem pickInjective {p : Nat} (odd : p%2=1) (z : Int) {x y : Fin p}
    (eq : pick odd z x=pick odd z y) : x=y := by
  have same := congrArg Fin.val eq
  obtain ⟨a,ha⟩ := coordLaw odd (2*z-1-2*x.val)
  obtain ⟨b,hb⟩ := coordLaw odd (2*z-1-2*y.val)
  change (coord odd (2*z-1-2*x.val)).val=(coord odd (2*z-1-2*y.val)).val at same
  apply boundedEq _ _
  apply cancelTwo odd
  exact ⟨a-b,by rw [Int.mul_sub (p:Int) a b];omega⟩

/-- The selected matching includes the distinguished coordinate when it is nonempty. -/
def matching {t p k : Nat} (j : Fin t) (odd : p%2=1) (even : k%2=0)
    (room : k≤p-1) : WithinClass.Matching j p k := by
  have enough : k≤p := by omega
  let z : Int := (j.val:Int)*j.val
  let point := PrimePartialLabels.embed enough
  refine ⟨fun i=>pick odd z (point i),PrimePartialLabels.reflect,?_,
    PrimePartialLabels.reflect_twice,?_,?_⟩
  · intro i h eq
    exact PrimePartialLabels.injective enough i h (pickInjective odd z eq)
  · intro i fix
    have value := congrArg Fin.val fix;have hi := i.isLt
    dsimp only [PrimePartialLabels.reflect] at value
    omega
  · intro i
    let x := point i
    let y := point (PrimePartialLabels.reflect i)
    have sum : x.val+y.val+1=p := PrimePartialLabels.sum_reflect enough odd i
    obtain ⟨a,ha⟩ := coordLaw odd (2*z-1-2*x.val)
    obtain ⟨b,hb⟩ := coordLaw odd (2*z-1-2*y.val)
    change (p:Int) ∣ ((coord odd (2*z-1-2*x.val)).val:Int)+
      (coord odd (2*z-1-2*y.val)).val-z
    apply cancelFour odd
    exact ⟨a+b-2,by rw [Int.mul_sub (p:Int) (a+b) 2,Int.mul_add (p:Int) a b];omega⟩

theorem contains {t p k : Nat} (j : Fin t) (odd : p%2=1) (even : k%2=0)
    (room : k≤p-1) (two : 2≤k) :
    (matching j odd even room).chosen ⟨0,by omega⟩ = mark odd j := by
  change coord odd (_ - 2 * ((PrimePartialLabels.embed (show k≤p by omega)
    (⟨0, by omega⟩ : Fin k)).val:Int)) = _
  have z : (PrimePartialLabels.embed (show k≤p by omega) (⟨0,by omega⟩ : Fin k)).val=0 := by
    simp [PrimePartialLabels.embed,show 1<k by omega]
  simp [z,mark]

/-- Consecutive classes, including the wraparound, have adjacent marked coordinates. -/
theorem adjacent {t p : Nat} (odd : p%2=1) (a b : Fin t)
    (next : (p:Int) ∣ (b.val:Int)-a.val-1) :
    PrimeFiber.Block (a,mark odd a) (b,mark odd b) := by
  let A : Int := a.val
  let B : Int := b.val
  let x := mark odd a
  let y := mark odd b
  obtain ⟨u,hu⟩ := coordLaw odd (2*(A*A)-1)
  obtain ⟨v,hv⟩ := coordLaw odd (2*(B*B)-1)
  change 4*(x.val:Int)-(2*(A*A)-1)=(p:Int)*u at hu
  change 4*(y.val:Int)-(2*(B*B)-1)=(p:Int)*v at hv
  change (p:Int) ∣ B-A-1 at next
  obtain ⟨w,hw⟩ := next
  have identity : (B-A-1)*(B-A+1)=B*B-2*(A*B)+A*A-1 := by grind
  rw [hw,Int.mul_assoc] at identity
  change (p:Int) ∣ (x.val:Int)+y.val-A*B
  apply cancelFour odd
  let term := w*(B-A+1)
  change (p:Int)*term=B*B-2*(A*B)+A*A-1 at identity
  refine ⟨u+v+term+term,?_⟩
  rw [Int.mul_add (p:Int) (u+v+term) term,Int.mul_add (p:Int) (u+v) term,Int.mul_add (p:Int) u v]
  omega

#print axioms matching
#print axioms contains
#print axioms adjacent
end Ramsey552.MarkedWithinClass
