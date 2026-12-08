import lemmas.PrimitiveFinite
import lemmas.PrimitiveBinaryNorm

/-!
A represented integer for which the excluded classes 0 modulo 3 and 4, 13
modulo 27 all contain feasible candidate exponents, even in the even-root
channel. The finite grid and quadratic-residue masks are checked in the kernel.
-/
namespace SunModerateExponent

def target : Nat := 6009713500803843031

private def masks : List (Nat × Nat) := [(3, 3), (7, 23), (11, 571), (19, 199411), (23, 340831), (31, 303908791), (67, 61808106872519771731), (79, 89932533647391829339959), (167, 6058870142380879454330449817022811454536025988063), (383, 647545172998134820625627072125767679815668818374617299498485208808346235928621867364602446548445019865435568296927)]

set_option maxRecDepth 10000 in
private theorem goodMasks : masks.all (fun t => SunPrimitiveFinite.validMask t.1 t.2) = true := by
  decide +kernel

private def blocked (m : Nat) : Bool :=
  (m % 8 == 7) || ((m % 27 == 0 && m % 81 != 0) ||
    masks.any (fun t => m % t.1 == 0 && m % (t.1*t.1) != 0))

private theorem square8 (x : Nat) :
    x^2%8 = 0 ∨ x^2%8 = 1 ∨ x^2%8 = 4 := by
  have table : ∀ i : Fin 8, i.val^2%8 = 0 ∨ i.val^2%8 = 1 ∨ i.val^2%8 = 4 := by decide
  simpa only [← Nat.pow_mod] using table ⟨x%8, Nat.mod_lt _ (by decide)⟩

private theorem noNorm {m : Nat} (hc : blocked m = true) (x y : Nat) : m ≠ x^2+y^2 := by
  rcases Bool.or_eq_true_iff.mp hc with h | h
  · have h8 := beq_iff_eq.mp h
    intro he
    rw [he] at h8
    have hx := square8 x
    have hy := square8 y
    omega
  rcases Bool.or_eq_true_iff.mp h with h | h
  · obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    have h3 : ∀ i j : Nat, 3 ∣ i^2+j^2 → 3∣i ∧ 3∣j :=
      fun _ _ hd => SunPrimitiveFinite.dvd_coords
        (by decide : SunPrimitiveFinite.validMask 3 3 = true) (Nat.mod_eq_zero_of_dvd hd)
    apply PrimitiveSelector.oddExactExcludesBinaryNorm (q:=3) (k:=1) (by decide) h3
    · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    · intro he
      exact bne_iff_ne.mp h2 (Nat.mod_eq_zero_of_dvd he)
  obtain ⟨⟨q,mask⟩,hm,hq⟩ := List.any_eq_true.mp h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hq
  exact SunPrimitiveFinite.excludesNorm (List.all_eq_true.mp goodMasks (q,mask) hm)
    (beq_iff_eq.mp h1) (bne_iff_ne.mp h2) x y

private def excluded (d : Nat) : Bool :=
  d % 3 == 0 || (d % 27 == 4 || d % 27 == 13)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem grid : ∀ a : Fin 2, ∀ b : Fin 20, ∀ c : Fin 2, ∀ d : Fin 14,
    excluded d.val = true →
    let f := 4^a.val*9^b.val + 4^c.val*25^d.val
    f ≤ target → blocked (target-f) = true := by decide +kernel

private theorem small {a w i j k : Nat}
    (he : target = (2^a*w)^2 + i^2+j^2+k^2) : a < 2 := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
  have hd : 8 ∣ (2^(2+u)*w)^2 :=
    ⟨2*(2^u*w)^2, by simp [Nat.pow_add, Nat.mul_pow, Nat.mul_assoc]; omega⟩
  have h0 := Nat.mod_eq_zero_of_dvd hd
  have hm : target%8 = 7 := by decide
  have hi := square8 i
  have hj := square8 j
  have hk := square8 k
  omega

private theorem expLt {p e k : Nat} (hp : 0<p) (hf : target < p^k)
    (he : p^e ≤ target) : e < k := by
  apply Nat.lt_of_not_ge
  intro h
  have := Nat.pow_le_pow_right hp h
  omega

/-- Every representation at this input avoids all eleven specified residues modulo 27. -/
theorem exponent_classes (a b c d x y : Nat)
    (eqn : target = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2) :
    d%3 ≠ 0 ∧ d%27 ≠ 4 ∧ d%27 ≠ 13 := by
  have ha := small eqn
  have hc : c < 2 := small (w:=5^d) (i:=2^a*3^b) (j:=x) (k:=y)
    (by rw [eqn, Nat.add_comm ((2^a*3^b)^2) ((2^c*5^d)^2)])
  have power (p e : Nat) : (p^e)^2 = (p^2)^e := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e 2]
  simp only [Nat.mul_pow, power] at eqn
  change target = 4^a*9^b + 4^c*25^d + x^2 + y^2 at eqn
  have hbu := Nat.le_mul_of_pos_left (9^b) (Nat.pow_pos (n:=a) (by decide : 0<4))
  have hdu := Nat.le_mul_of_pos_left (25^d) (Nat.pow_pos (n:=c) (by decide : 0<4))
  have hb : b < 20 := expLt (by decide : 0<9) (by decide) (by omega)
  have hd : d < 14 := expLt (by decide : 0<25) (by decide) (by omega)
  have none : excluded d ≠ true := by
    intro bad
    have block := grid ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ bad
    change 4^a*9^b + 4^c*25^d ≤ target →
      blocked (target-(4^a*9^b+4^c*25^d)) = true at block
    exact noNorm (block (by omega)) x y (by omega)
  simpa [excluded] using none

/-- The primitive witness uses second exponent 1, and even the excluded
second exponent 13 is feasible by size with the extra factor 2. -/
theorem represented :
    target = (2^0*3^0)^2 + (2^0*5^1)^2 + 2451471701^2 + 98^2 ∧
    target % 72 = 7 ∧ 4*25^13 + 36 ≤ target ∧ target < 25^14 := by decide

#print axioms exponent_classes
#print axioms represented
end SunModerateExponent
