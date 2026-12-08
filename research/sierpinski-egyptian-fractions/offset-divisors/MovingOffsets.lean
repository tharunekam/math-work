import Mathlib

/-! Both registered divisor alternatives fail for endpoint divisors of every
large moving offset. For prime indices this includes all divisors. -/
namespace Sierpinski.MovingOffsets

def Endpoint (C k a : ℕ) : Prop := a∣C ∨ ∃ d : ℕ, d∣C ∧ a=k*d

theorem divisor_split {q C a : ℕ} (hq : q.Prime) (ha : a∣C*q) :
    a∣C ∨ ∃ d : ℕ, d∣C ∧ a=q*d := by
  obtain ⟨b,hb⟩ := ha
  have qdiv : q∣a*b := by rw [←hb]; exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp qdiv with hqa | hqb
  · obtain ⟨d,hd⟩ := hqa
    have eq : C*q=(d*b)*q := by rw [hb,hd]; ring
    exact Or.inr ⟨d,⟨b,Nat.mul_right_cancel hq.pos eq⟩,hd⟩
  · obtain ⟨e,he⟩ := hqb
    have eq : C*q=(a*e)*q := by rw [hb,he]; ring
    exact Or.inl ⟨e,Nat.mul_right_cancel hq.pos eq⟩

theorem q_class {m s q : ℕ} (eq : s*q=m+1) : s*q ≡ 1 [MOD m] := by
  show (s*q)%m=1%m
  rw [eq,Nat.add_comm m 1,Nat.add_mod_right]

private theorem scaled_divisor {q s C m a : ℕ} (hs : 0<s) (hC : 0<C)
    (eq : s*q=m+1) (ha : Endpoint C q a) :
    ∃ A : ℕ, 0<A ∧ A≤s*C ∧ s*a ≡ A [MOD m] := by
  rcases ha with d | ⟨d,hd,rfl⟩
  · exact ⟨s*a,Nat.mul_pos hs (Nat.pos_of_dvd_of_pos d hC),
      Nat.mul_le_mul_left s (Nat.le_of_dvd hC d),Nat.ModEq.refl _⟩
  · have bound : d≤s*C := by
      calc
        d ≤ C := Nat.le_of_dvd hC hd
        _ ≤ s*C := by simpa using (Nat.mul_le_mul_right C (show 1≤s by omega))
    exact ⟨d,Nat.pos_of_dvd_of_pos hd hC,bound,
      by simpa only [Nat.mul_assoc,Nat.one_mul] using (q_class eq).mul_right d⟩

theorem no_pair_at_large_representative_gap {m p q s C t : ℕ} (hs : 0<s) (hC : 0<C)
    (eq : s*q=m+1) (hp : p≡t [MOD m]) (ht : 1≤t) (gap : (t+1)*(s*C)<m)
    {a b : ℕ} (ha : Endpoint C q a) (hb : Endpoint C q b) :
    ¬(m∣a+b ∨ m∣a+p*b) := by
  obtain ⟨A,hA,Ale,ra⟩ := scaled_divisor hs hC eq ha
  obtain ⟨B,_,Ble,rb⟩ := scaled_divisor hs hC eq hb
  have exclude (u v : ℕ) (hv : v≤t) (uv : u≡v [MOD m]) (hd : m∣a+u*b) : False := by
    have multiple : m∣s*(a+u*b) := dvd_mul_of_dvd_right hd s
    have congr : s*(a+u*b) ≡ A+v*B [MOD m] := calc
      s*(a+u*b) = s*a+u*(s*b) := by ring
      _ ≡ A+v*B [MOD m] := ra.add (uv.mul rb)
    have sum_lt : A+v*B<m := calc
      A+v*B ≤ s*C+t*(s*C) := Nat.add_le_add Ale (Nat.mul_le_mul hv Ble)
      _ = (t+1)*(s*C) := by ring
      _ < m := gap
    have vanishes : (A+v*B)%m=0 :=
      (show (A+v*B)%m=(s*(a+u*b))%m from congr.symm).trans (Nat.mod_eq_zero_of_dvd multiple)
    rw [Nat.mod_eq_of_lt sum_lt] at vanishes
    omega
  rintro (h | h)
  · exact exclude 1 1 ht (Nat.ModEq.refl _) (by simpa using h)
  · exact exclude p t (Nat.le_refl _) hp h

private theorem max_rep {s u C : ℕ} (hs : 5≤s) (hu : 0<u)
    (factor : s*u=278460) (scale : 5*C=278460+s) :
    (u+2)*C≤3101765942 := by
  have aux : 10*s+5*(278460*u)≤278460*(s*u)+50 := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hs
    rw [hv]
    have lower : 10≤278460*u := by omega
    nlinarith only [Nat.mul_le_mul_left v lower]
  rw [factor] at aux
  have scaled := congrArg (fun z : ℕ => z*u) scale
  dsimp only at scaled
  nlinarith only [aux,factor,scale,scaled]

/-- A moving shift has a valid bounded x, but neither allowed divisibility
holds for any two endpoint divisors, once q reaches the explicit threshold. -/
theorem moving_endpoints_fail {s q : ℕ} (large : 3101765943≤q)
    (sdiv : s∣278460) (five : 5∣s) :
    let p := 278460*q+1
    let x := ((278460+s)/5)*q
    p<5*x ∧ 5*x≤3*p ∧
      ∀ a b : ℕ, Endpoint ((278460+s)/5) q a → Endpoint ((278460+s)/5) q b →
        ¬((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  let u := 278460/s
  let C := (278460+s)/5
  let m := s*q-1
  have sp : 0<s := Nat.pos_of_dvd_of_pos sdiv (by decide)
  have sle : s≤278460 := Nat.le_of_dvd (by decide) sdiv
  have s5 : 5≤s := Nat.le_of_dvd sp five
  have su : s*u=278460 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sdiv
  have up : 0<u := by
    by_contra! h
    have hz : u=0 := by omega
    simp [hz] at su
  have sc : 5*C=278460+s := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (dvd_add (by decide : 5∣278460) five)
  have cp : 0<C := by omega
  have sqq : 2≤s*q := by nlinarith only [Nat.mul_le_mul s5 large]
  have sqm : s*q=m+1 := by dsimp [m]; omega
  have pm : 278460*q+1 ≡ u+1 [MOD m] := calc
    278460*q+1 = (s*q)*u+1 := by rw [←su]; ring
    _ ≡ 1*u+1 [MOD m] := ((q_class sqm).mul_right u).add_right 1
    _ = u+1 := by simp
  have max := max_rep s5 up su sc
  have lower : (u+2)*C+1≤q := by omega
  have multiplied := Nat.mul_le_mul_left s lower
  have gap : (u+1+1)*(s*C)<m := by
    have bound : (u+1+1)*(s*C)+s≤s*q := by nlinarith only [multiplied]
    omega
  have id : 5*(C*q)=278460*q+s*q := by rw [←Nat.mul_assoc,sc,Nat.add_mul]
  have upper := Nat.mul_le_mul_right q sle
  have off : 5*(C*q)-(278460*q+1)=m := by omega
  change 278460*q+1<5*(C*q) ∧ 5*(C*q)≤3*(278460*q+1) ∧ _
  refine ⟨by omega,by omega,?_⟩
  intro a b ha hb
  rw [show 5*((278460+s)/5*q)-(278460*q+1)=m from off]
  exact no_pair_at_large_representative_gap sp cp sqm pm (by omega) gap ha hb

/-- When the index is prime every divisor is an endpoint divisor. -/
theorem moving_shift_fails {s q : ℕ} (hq : q.Prime) (large : 3101765943≤q)
    (sdiv : s∣278460) (five : 5∣s) :
    let p := 278460*q+1
    let x := ((278460+s)/5)*q
    p<5*x ∧ 5*x≤3*p ∧
      ∀ a b : ℕ, a∣x → b∣x → ¬((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  obtain ⟨h1,h2,h3⟩ := moving_endpoints_fail large sdiv five
  exact ⟨h1,h2,fun a b ha hb => h3 a b (divisor_split hq ha) (divisor_split hq hb)⟩

/-- Applies directly at the public unbounded child's cutoff, including
composite indices if both selected divisors are endpoint divisors. -/
theorem registered_unbounded_endpoint_obstruction {p k s : ℕ} (index : p=278460*k+1)
    (tail : 100000000000000000<p) (sdiv : s∣278460) (five : 5∣s) :
    let x := ((278460+s)/5)*k
    p<5*x ∧ 5*x≤3*p ∧
      ∀ a b : ℕ, Endpoint ((278460+s)/5) k a → Endpoint ((278460+s)/5) k b →
        ¬((5*x-p)∣a+b ∨ (5*x-p)∣a+p*b) := by
  have large : 3101765943≤k := by omega
  simpa only [index] using moving_endpoints_fail large sdiv five

/-- Classification of eligible scale divisors for a prime index. -/
theorem fixed_or_moving {d q : ℕ} (hq : q.Prime) (large : 5<q)
    (div : d∣278460*q) (five : 5∣d) :
    d∣278460 ∨ ∃ s : ℕ, s∣278460 ∧ 5∣s ∧ d=s*q := by
  rcases divisor_split hq div with h | ⟨s,hs,hd⟩
  · exact Or.inl h
  · have qnot : ¬5∣q := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq).mp h
      omega
    rw [hd] at five
    exact Or.inr ⟨s,hs,((show Nat.Prime 5 from by decide).dvd_mul.mp five).resolve_left qnot,
      hd.trans (Nat.mul_comm _ _)⟩

end Sierpinski.MovingOffsets
