import lemmas.PrimitiveInertFactor
import lemmas.PrimitivePigeonhole
import lemmas.PrimitiveLocalLift
import lemmas.PrimitiveCrtCoordinates

/-!
# Binary norms at odd primes

Squares of the representatives from zero to (q-1)/2 form more than half
of the residues modulo q. Intersecting them with their translate through
the target gives a binary norm. A nonzero target has a unit coordinate,
so the representation lifts to every positive prime-power precision.
-/

namespace PrimitiveSelector

private theorem primeUnit {q a : Nat} (pr : PrimeByDivisors q) (h : ¬q ∣ a) :
    q.Coprime a := by
  rcases pr.2 (q.gcd a) (Nat.gcd_dvd_left q a) with one | eq
  · exact one
  · exact False.elim (h (eq ▸ Nat.gcd_dvd_right q a))

private theorem distinctBelowHalf {q a b : Nat} (pr : PrimeByDivisors q) (odd : q%2=1)
    (ha : a ≤ q/2) (lt : b < a) : a^2%q ≠ b^2%q := by
  intro eq
  have fac : a^2-b^2 = (a+b)*(a-b) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
    have id : (b+k)^2 = b^2 + (b+k+b)*k := by
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
      ac_rfl
    rw [id, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  have div := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
  rw [fac] at div
  have sumUnit : q.Coprime (a+b) := by
    apply primeUnit pr
    intro h
    have := Nat.le_of_dvd (by omega : 0 < a+b) h
    omega
  have := Nat.le_of_dvd (by omega : 0 < a-b) (sumUnit.dvd_of_dvd_mul_left div)
  omega

private theorem halfInjective {q a b : Nat} (pr : PrimeByDivisors q) (odd : q%2=1)
    (ha : a ≤ q/2) (hb : b ≤ q/2) (eq : a^2%q=b^2%q) : a=b := by
  by_cases lt : b < a
  · exact False.elim (distinctBelowHalf pr odd ha lt eq)
  by_cases gt : a < b
  · exact False.elim (distinctBelowHalf pr odd hb gt eq.symm)
  omega

private def complement (q t r : Nat) := (t%q + q - r%q)%q

private theorem complementSum {q : Nat} (positive : 0 < q) (t r : Nat) :
    (r + complement q t r)%q = t%q := by
  have small := Nat.mod_lt r positive
  have remove : r%q + (t%q + q - r%q) = t%q+q := by omega
  unfold complement
  calc
    _ = (r%q + (t%q + q - r%q))%q := by
      let w := t%q + q - r%q
      change (r+w%q)%q=(r%q+w)%q
      calc
        _ = (r%q+w%q)%q := by rw [Nat.add_mod r, Nat.mod_mod]
        _ = _ := by symm; rw [Nat.add_mod, Nat.mod_mod]
    _ = t%q := by rw [remove, Nat.add_mod_right, Nat.mod_mod]

private theorem complementInjective {q t a b : Nat} (pos : 0 < q)
    (eq : complement q t a = complement q t b) : a%q = b%q := by
  have hl := complementSum pos t a
  have hr := complementSum pos t b
  rw [eq] at hl
  obtain ⟨i,j,same⟩ := Nat.mod_eq_mod_iff.mp (hl.trans hr.symm)
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩

private theorem mappedRange {n : Nat} {f : Nat → Nat}
    (injective : ∀ a < n, ∀ b < n, f a=f b → a=b) :
    ((List.range n).map f).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp_of_mem (fun ha hb distinct eq =>
    distinct (injective _ (List.mem_range.mp ha) _ (List.mem_range.mp hb) eq)))

/-- Every residue modulo an odd natural prime is a sum of two squares. -/
theorem binaryNormResidue {q : Nat} (pr : PrimeByDivisors q) (odd : q%2=1) (t : Nat) :
    ∃ a b : Nat, (a^2+b^2)%q=t%q := by
  let L := List.range (q/2+1)
  let A := L.map (fun a => a^2%q)
  let B := L.map (fun b => complement q t (b^2))
  have pos : 0 < q := by have := pr.1; omega
  have da : A.Nodup := mappedRange (by
    intro a ha b hb eq
    exact halfInjective pr odd (by omega) (by omega) eq)
  have db : B.Nodup := mappedRange (by
    intro a ha b hb eq
    exact halfInjective pr odd (by omega) (by omega) (complementInjective pos eq))
  have ba : ∀ r ∈ A, r < q := by
    intro r hr
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hr
    exact Nat.mod_lt _ pos
  have bb : ∀ r ∈ B, r < q := by
    intro r hr
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hr
    exact Nat.mod_lt _ pos
  have len : q < A.length+B.length := by
    simp only [A,B,L,List.length_map,List.length_range]
    omega
  obtain ⟨r,ra,rb⟩ := residue_in_both da db ba bb len
  obtain ⟨a,_,ha⟩ := List.mem_map.mp ra
  obtain ⟨b,_,hb⟩ := List.mem_map.mp rb
  have eq : a^2%q = complement q t (b^2) := ha.trans hb.symm
  refine ⟨a,b,?_⟩
  calc
    _ = (b^2 + (a^2%q))%q := by rw [Nat.add_comm (a^2)]; simp [Nat.add_mod]
    _ = t%q := by rw [eq]; exact complementSum pos t _

/-- A nonzero target has a representation with first coordinate a unit. -/
theorem binaryNormUnitResidue {q t : Nat} (pr : PrimeByDivisors q) (odd : q%2=1)
    (nz : ¬q ∣ t) : ∃ a b : Nat, q.Coprime (2*a) ∧ (a^2+b^2)%q=t%q := by
  obtain ⟨x,y,root⟩ := binaryNormResidue pr odd t
  have two : q.Coprime 2 := primeUnit pr (by
    intro div
    have := Nat.le_of_dvd (by decide : 0 < 2) div
    have := pr.1
    omega)
  by_cases xzero : q ∣ x
  · have ynz : ¬q ∣ y := by
      intro yzero
      have hx : q ∣ x^2 := by rw [Nat.pow_two]; exact Nat.dvd_trans xzero (Nat.dvd_mul_right _ _)
      have hy : q ∣ y^2 := by rw [Nat.pow_two]; exact Nat.dvd_trans yzero (Nat.dvd_mul_right _ _)
      exact nz (Nat.dvd_of_mod_eq_zero (root.symm.trans (Nat.mod_eq_zero_of_dvd (Nat.dvd_add hx hy))))
    exact ⟨y,x,two.mul_right (primeUnit pr ynz),by rw [Nat.add_comm]; exact root⟩
  · exact ⟨x,y,two.mul_right (primeUnit pr xzero),root⟩

/-- Binary norm surjectivity on all unit residues at every positive power
of an odd prime, with a single coordinate chosen for lifting. -/
theorem binaryNormPrimePower {q : Nat} (pr : PrimeByDivisors q) (odd : q%2=1)
    (t : Int) (nz : ¬(q : Int) ∣ t) (i : Nat) :
    ∃ x y : Int, (q : Int)^(i+1) ∣ t-(x^2+y^2) := by
  have qp : 0 < (q : Int) := by have := pr.1; omega
  let r := (t%(q : Int)).toNat
  have castR : (r : Int) = t%(q : Int) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have small : r < q := by have := Int.emod_lt_of_pos t qp; omega
  have nonzero : ¬q ∣ r := by
    intro div
    have z := Nat.mod_eq_zero_of_dvd div
    rw [Nat.mod_eq_of_lt small] at z
    apply nz
    apply Int.dvd_of_emod_eq_zero
    omega
  obtain ⟨a,b,unit,root⟩ := binaryNormUnitResidue pr odd nonzero
  obtain ⟨v,u,bezout⟩ := SunPrimitiveCrtCoordinates.bezout_nat q (2*a)
  have gcd : q.gcd (2*a)=1 := unit
  rw [gcd] at bezout
  have inverse : (q : Int) ∣ 2*(a : Int)*u-1 := by
    refine ⟨-v,?_⟩
    simp only [Int.natCast_mul, Int.natCast_one] at bezout
    grind
  have base : (q : Int) ∣ t-((a : Int)^2+(b : Int)^2) := by
    apply Int.dvd_of_emod_eq_zero
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    have fact := congrArg (fun w : Nat => (w : Int)) root
    rw [Nat.mod_eq_of_lt small] at fact
    rw [← castR, ← fact]
    simp only [← Int.ofNat_mod_ofNat, Int.natCast_add, Int.natCast_pow]
  obtain ⟨x,_,lift⟩ := SunPrimitiveLocalLift.lift_binary_norm q a b t u inverse base i
  exact ⟨x,b,lift⟩

#print axioms binaryNormResidue
#print axioms binaryNormUnitResidue
#print axioms binaryNormPrimePower

end PrimitiveSelector
