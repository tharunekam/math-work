import lemmas.PrimitiveInertPrime
import lemmas.PrimitiveInertFactor

/-!
# Fermat's congruence and the unconditional anisotropy bridge

Multiplication by a nonzero residue permutes the natural representatives
1 through q-1 at a prime q. Cancelling their product proves Fermat's
congruence using only Lean core. This discharges the power-law input of
the inert-prime binary-norm criterion.
-/

namespace PrimitiveSelector

private theorem coprimeOfPrime {q a : Nat} (pr : PrimeByDivisors q) (h : ¬q ∣ a) :
    q.Coprime a := by
  rcases pr.2 (q.gcd a) (Nat.gcd_dvd_left q a) with one | self
  · exact one
  · exact False.elim (h (self ▸ Nat.gcd_dvd_right q a))

private theorem cancelGreater {q z a b : Nat} (unit : q.Coprime z) (le : b ≤ a)
    (eq : z*a%q=z*b%q) : a%q=b%q := by
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
  rw [← Nat.mul_sub] at hd
  obtain ⟨t,ht⟩ := unit.dvd_of_dvd_mul_left hd
  rw [Nat.mul_comm q t] at ht
  exact Nat.mod_eq_mod_iff.mpr ⟨0,t,by omega⟩

private theorem cancelUnit {q z a b : Nat} (unit : q.Coprime z)
    (eq : z*a%q=z*b%q) : a%q=b%q := by
  by_cases le : b ≤ a
  · exact cancelGreater unit le eq
  · exact (cancelGreater unit (by omega) eq.symm).symm

private def residues (q : Nat) := List.range' 1 (q-1)

private theorem mem_residues {a q : Nat} : a ∈ residues q ↔ 0 < a ∧ a < q := by
  unfold residues
  rw [List.mem_range']
  constructor
  · rintro ⟨i,hi,ha⟩
    omega
  · rintro ⟨ha,hq⟩
    exact ⟨a-1,by omega,by omega⟩

private theorem permuted {q z : Nat} (unit : q.Coprime z) (hq : 1 < q) :
    ((residues q).map (fun b => z*b%q)).Perm (residues q) := by
  let xs := residues q
  let f := fun b : Nat => z*b%q
  have distinct : xs.Nodup := List.nodup_range'
  have inj {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs) (eq : f a = f b) : a=b := by
    have result := cancelUnit unit eq
    rw [Nat.mod_eq_of_lt (mem_residues.mp ha).2,
      Nat.mod_eq_of_lt (mem_residues.mp hb).2] at result
    exact result
  have mdistinct : (xs.map f).Nodup :=
    List.pairwise_map.mpr (distinct.imp_of_mem fun ha hb dne eq => dne (inj ha hb eq))
  have inside : xs.map f ⊆ xs := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨bp,bsmall⟩ := mem_residues.mp hb
    apply mem_residues.mpr
    have upper : f b < q := Nat.mod_lt _ (by omega)
    refine ⟨?_, upper⟩
    by_cases hz : f b = 0
    · have div := unit.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hz)
      have := Nat.le_of_dvd bp div
      omega
    · omega
  apply (List.perm_ext_iff_of_nodup mdistinct distinct).mpr
  intro a
  refine ⟨fun h => inside h, ?_⟩
  intro member
  apply Decidable.byContradiction
  intro missing
  have larger : (a :: xs.map f).Nodup := List.nodup_cons.mpr ⟨missing,mdistinct⟩
  have sub : a :: xs.map f ⊆ xs := by
    intro b hb
    rcases List.mem_cons.mp hb with eq | h
    · exact eq ▸ member
    · exact inside h
  have := larger.length_le_of_subset sub
  simp at this
  omega

private theorem scaledProduct (xs : List Nat) (z q : Nat) :
    (xs.map (fun b => z*b%q)).prod % q = (z^xs.length * xs.prod)%q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    calc
      _ = ((z*a)*(z^xs.length*xs.prod))%q := by
        rw [Nat.mul_mod (z*a%q), Nat.mod_mod, ih, ← Nat.mul_mod]
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

private theorem productUnit {q : Nat} (xs : List Nat)
    (units : ∀ a ∈ xs, q.Coprime a) : q.Coprime xs.prod := by
  induction xs with
  | nil => exact Nat.coprime_one_right _
  | cons a xs ih =>
    exact (units a (by simp)).mul_right (ih (by intro b hb; exact units b (by simp [hb])))

/-- Fermat's little theorem at a natural prime characterized by its divisors. -/
theorem fermatPrimeByDivisors {q : Nat} (pr : PrimeByDivisors q)
    (z : Nat) (nz : ¬q ∣ z) : z^(q-1)%q = 1 := by
  let xs := residues q
  have perm := permuted (coprimeOfPrime pr nz) pr.1
  have prods : (xs.map (fun b => z*b%q)).prod = xs.prod := by
    simpa only [List.prod_eq_foldr] using
      perm.foldr_eq' (f:=fun a b : Nat => a*b) (by intro a ha b hb t; exact Nat.mul_left_comm b a t) 1
  have len : xs.length = q-1 := List.length_range'
  have eq := scaledProduct xs z q
  rw [prods,len] at eq
  have units : q.Coprime xs.prod := productUnit xs (by
    intro a ha
    apply coprimeOfPrime pr
    intro div
    obtain ⟨pos,small⟩ := mem_residues.mp ha
    have := Nat.le_of_dvd pos div
    omega)
  have key : (xs.prod*z^(q-1))%q = (xs.prod*1)%q := by
    rw [Nat.mul_comm xs.prod, Nat.mul_one]
    exact eq.symm
  exact (cancelUnit units key).trans (Nat.mod_eq_of_lt pr.1)

/-- At any prime congruent to three modulo four, divisibility of a binary
norm by q forces divisibility of both coordinates. -/
theorem primeBinaryNormCoordinates {q : Nat} (pr : PrimeByDivisors q)
    (residue : q%4=3) (x y : Nat) (norm : q ∣ x^2+y^2) : q ∣ x ∧ q ∣ y :=
  inertPrimeAnisotropy residue (fermatPrimeByDivisors pr) x y norm

#print axioms fermatPrimeByDivisors
#print axioms primeBinaryNormCoordinates

end PrimitiveSelector
