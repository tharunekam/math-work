import lemmas.PrimitiveFinite
import lemmas.PrimitiveBinaryNorm

/-! The exact least second restricted root at a primitive input. -/
namespace SunFiniteLeast3125

def target : Nat := 582782865204055

private def masks : List (Nat × Nat) := [(3, 3), (7, 23), (11, 571), (19, 199411), (23, 340831), (31, 303908791), (43, 3678700564051), (47, 4626135339999), (59, 156326468341437115), (67, 61808106872519771731), (83, 2911111237809585785085595), (103, 1760368345969468176824550810519), (131, 736595995152387833549853625256200223419), (139, 264983527547230301571683161851591864167155), (1307, 842314626362967857132651112257611422532605491989365230839090965598830148440785627622931200946971338557217387571043374475680424696327887417145603405749385868692942099789857715586219536108435921067958156047267230612563254876339950132687748125115730361385981992663036052159409897058197758572231034732344893390946067960870160819563988154497338717629928876860858198431473536991769157948960951441051), (1747, 3322294725856093741889337287659567956707017975659852730367310352895201285268703856033138939759749205724087388286018043608455212328782279039410220605389232594843779771013411573708683843091085290892825797232248069324884034719300229112082340301224892467045140457626914940056457590971642527611676026301107365219211760620722338484131385186268879768735499925132551062507491377287108940574466784856634047721543904248586765503580270375766330918764031278109069628927624202700720482228451219656082239827569319504951539957676461274154579)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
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

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private theorem grid : ∀ a : Fin 2, ∀ b : Fin 16, ∀ c : Fin 2, ∀ d : Fin 5,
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

/-- Every second restricted root at this input is at least 3125. -/
theorem lower_bound (a b c d x y : Nat)
    (eqn : target = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2) :
    3125 ≤ 2^c*5^d := by
  apply Nat.le_of_not_lt
  intro bad
  have hu := Nat.le_mul_of_pos_left (5^d) (Nat.pow_pos (n:=c) (by decide : 0<2))
  have hd : d < 5 := by
    apply Nat.lt_of_not_ge
    intro h
    have hpow := Nat.pow_le_pow_right (by decide : 0<5) h
    change 3125 ≤ 5^d at hpow
    omega
  have ha := small eqn
  have hc : c < 2 := small (w:=5^d) (i:=2^a*3^b) (j:=x) (k:=y)
    (by rw [eqn, Nat.add_comm ((2^a*3^b)^2) ((2^c*5^d)^2)])
  have power (p e : Nat) : (p^e)^2 = (p^2)^e := by
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm e 2]
  simp only [Nat.mul_pow, power] at eqn
  change target = 4^a*9^b + 4^c*25^d + x^2 + y^2 at eqn
  have hbu := Nat.le_mul_of_pos_left (9^b) (Nat.pow_pos (n:=a) (by decide : 0<4))
  have hb : b < 16 := expLt (by decide : 0<9) (by decide) (by omega)
  have block := grid ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩
  change 4^a*9^b + 4^c*25^d ≤ target →
    blocked (target-(4^a*9^b+4^c*25^d)) = true at block
  exact noNorm (block (by omega)) x y (by omega)

/-- A witness attains the lower bound. -/
theorem least_second_root :
    target = (2^0*3^0)^2 + (2^0*5^5)^2 + 19385698^2 + 14386715^2 ∧
    target % 8 = 7 ∧
    ∀ a b c d x y : Nat,
      target = (2^a*3^b)^2 + (2^c*5^d)^2 + x^2 + y^2 → 3125 ≤ 2^c*5^d :=
  ⟨by decide, by decide, lower_bound⟩

#print axioms lower_bound
#print axioms least_second_root
end SunFiniteLeast3125
