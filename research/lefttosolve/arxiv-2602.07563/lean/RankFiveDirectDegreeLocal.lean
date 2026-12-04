import RankFiveDirectModel
noncomputable section
open Polynomial
open scoped Polynomial
namespace WastlundRankFiveDirect
open WastlundRankFiveBoxData WastlundRankFiveBoxArithmetic
theorem map_horner {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : R) (c : Dim → R) : f (horner x c) = horner (f x) (fun i => f (c i)) := by
  simp only [horner, map_add, map_mul]

theorem map_value {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y u : R) :
    f (value (fun a : ℤ => (a:R)) x y u) = value (fun a : ℤ => (a:S)) (f x) (f y) (f u) := by
  simp only [value, map_horner, map_intCast]

theorem map_difference {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x y t : R) : f (difference x y t) = difference (f x) (f y) (f t) := by
  unfold difference forwardNumerator horizon
  simp only [map_value, map_add, map_sub, map_mul, map_ofNat, map_natCast, map_zero, map_one]

set_option maxRecDepth 65536
set_option maxHeartbeats 1200000

theorem zero_by_grid (d : ℕ) (p : ℂ[X]) (hd : p.natDegree ≤ d)
    (h : ∀ i : Fin (d+1), p.eval ((i.val : ℕ) : ℂ) = 0) (v : ℂ) : p.eval v = 0 := by
  have hf : Function.Injective (fun i : Fin (d+1) => ((i.val : ℕ) : ℂ)) := by
    intro i j hij
    change (i.val : ℂ) = (j.val : ℂ) at hij
    apply Fin.ext
    exact_mod_cast hij
  have hp := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hf h
    (by simpa using Nat.lt_succ_of_le hd)
  rw [hp, Polynomial.eval_zero]


private abbrev BD (a : ℂ[X]) (d : ℕ) := a.natDegree ≤ d
private theorem plus {a b : ℂ[X]} {i j : ℕ} (ha : BD a i) (hb : BD b j) :
    BD (a+b) (max i j) := natDegree_add_le_of_le ha hb
private theorem minus {a b : ℂ[X]} {i j : ℕ} (ha : BD a i) (hb : BD b j) :
    BD (a-b) (max i j) := natDegree_sub_le_of_le ha hb
private theorem times {a b : ℂ[X]} {i j : ℕ} (ha : BD a i) (hb : BD b j) :
    BD (a*b) (i+j) := natDegree_mul_le_of_le ha hb
private theorem number (k : ℕ) : BD (k : ℂ[X]) 0 := by simp [BD]

private theorem literalZero : BD (0 : ℂ[X]) 0 := by simp [BD]
private theorem literalOne : BD (1 : ℂ[X]) 0 := by simp [BD]

private def forwardGrade (dm dn dz : ℕ) : ℕ :=
  let bh1 := (max dn 0)
  let bh2 := (max dn 0)
  let bh3 := (max dn 0)
  let bh4 := (max dn 0)
  let bh5 := (max dn 0)
  let bd10 := (max ((max dm 0)+bh1) (0+dz))
  let bd11 := bh1
  let bd20 := (max ((max dm 0)+bh2) (0+dz))
  let bd21 := (max ((max dm 0)+bh2) (0+dz))
  let bd22 := bh2
  let bd30 := (max ((max dm 0)+bh3) (0+dz))
  let bd31 := (max ((max dm 0)+bh3) (0+dz))
  let bd32 := (max ((max dm 0)+bh3) (0+dz))
  let bd33 := bh3
  let bd40 := (max ((max dm 0)+bh4) (0+dz))
  let bd41 := (max ((max dm 0)+bh4) (0+dz))
  let bd42 := (max ((max dm 0)+bh4) (0+dz))
  let bd43 := (max ((max dm 0)+bh4) (0+dz))
  let bd44 := bh4
  let bd50 := (max ((max dm 0)+bh5) (0+dz))
  let bd51 := (max ((max dm 0)+bh5) (0+dz))
  let bd52 := (max ((max dm 0)+bh5) (0+dz))
  let bd53 := (max ((max dm 0)+bh5) (0+dz))
  let bd54 := (max ((max dm 0)+bh5) (0+dz))
  let bd55 := bh5
  let bn00 := 0
  let bn10 := ((bh1+0)+bn00)
  let bn11 := (max ((dz+0)+bn10) ((bh1+bd10)+bn00))
  let bn20 := ((bh2+bd11)+bn10)
  let bn21 := (max (max ((bh2+bd20)+bn11) ((((0+(max dm 0))+dz)+0)+bn20)) ((((max dm 0)+bh2)+(bd11+bd20))+bn10))
  let bn22 := (max ((dz+0)+bn21) ((bh2+(bd20+bd21))+bn11))
  let bn30 := ((bh3+(bd21+bd22))+bn20)
  let bn31 := (max (max ((bh3+(bd22+bd30))+bn21) ((((0+(max dm 0))+dz)+0)+bn30)) ((((max dm 0)+bh3)+((bd21+bd22)+bd30))+bn20))
  let bn32 := (max (max ((bh3+(bd30+bd31))+bn22) ((((0+(max dm 0))+dz)+0)+bn31)) ((((max dm 0)+bh3)+((bd22+bd30)+bd31))+bn21))
  let bn33 := (max ((dz+0)+bn32) ((bh3+((bd30+bd31)+bd32))+bn22))
  let bn40 := ((bh4+((bd31+bd32)+bd33))+bn30)
  let bn41 := (max (max ((bh4+((bd32+bd33)+bd40))+bn31) ((((0+(max dm 0))+dz)+0)+bn40)) ((((max dm 0)+bh4)+(((bd31+bd32)+bd33)+bd40))+bn30))
  let bn42 := (max (max ((bh4+((bd33+bd40)+bd41))+bn32) ((((0+(max dm 0))+dz)+0)+bn41)) ((((max dm 0)+bh4)+(((bd32+bd33)+bd40)+bd41))+bn31))
  let bn43 := (max (max ((bh4+((bd40+bd41)+bd42))+bn33) ((((0+(max dm 0))+dz)+0)+bn42)) ((((max dm 0)+bh4)+(((bd33+bd40)+bd41)+bd42))+bn32))
  let bn44 := (max ((dz+0)+bn43) ((bh4+(((bd40+bd41)+bd42)+bd43))+bn33))
  let bn50 := ((bh5+(((bd41+bd42)+bd43)+bd44))+bn40)
  let bn51 := (max (max ((bh5+(((bd42+bd43)+bd44)+bd50))+bn41) ((((0+(max dm 0))+dz)+0)+bn50)) ((((max dm 0)+bh5)+((((bd41+bd42)+bd43)+bd44)+bd50))+bn40))
  let bn52 := (max (max ((bh5+(((bd43+bd44)+bd50)+bd51))+bn42) ((((0+(max dm 0))+dz)+0)+bn51)) ((((max dm 0)+bh5)+((((bd42+bd43)+bd44)+bd50)+bd51))+bn41))
  let bn53 := (max (max ((bh5+(((bd44+bd50)+bd51)+bd52))+bn43) ((((0+(max dm 0))+dz)+0)+bn52)) ((((max dm 0)+bh5)+((((bd43+bd44)+bd50)+bd51)+bd52))+bn42))
  let bn54 := (max (max ((bh5+(((bd50+bd51)+bd52)+bd53))+bn44) ((((0+(max dm 0))+dz)+0)+bn53)) ((((max dm 0)+bh5)+((((bd44+bd50)+bd51)+bd52)+bd53))+bn43))
  let bn55 := (max ((dz+0)+bn54) ((bh5+((((bd50+bd51)+bd52)+bd53)+bd54))+bn44))
  bn55

private theorem forward_bd (m n z : ℂ[X]) (dm dn dz : ℕ) (hm : BD m dm) (hn : BD n dn)
    (hz : BD z dz) : BD (forwardNumerator m n z) (forwardGrade dm dn dz) := by
  let h1 : ℂ[X] := (n-4)
  let bh1 : ℕ := (max dn 0)
  have hh1 : BD h1 bh1 := (minus hn (number 4))
  let h2 : ℂ[X] := (n-3)
  let bh2 : ℕ := (max dn 0)
  have hh2 : BD h2 bh2 := (minus hn (number 3))
  let h3 : ℂ[X] := (n-2)
  let bh3 : ℕ := (max dn 0)
  have hh3 : BD h3 bh3 := (minus hn (number 2))
  let h4 : ℂ[X] := (n-1)
  let bh4 : ℕ := (max dn 0)
  have hh4 : BD h4 bh4 := (minus hn literalOne)
  let h5 : ℂ[X] := (n-0)
  let bh5 : ℕ := (max dn 0)
  have hh5 : BD h5 bh5 := (minus hn literalZero)
  let d10 : ℂ[X] := (((m-0)*h1)-(1*z))
  let bd10 : ℕ := (max ((max dm 0)+bh1) (0+dz))
  have hd10 : BD d10 bd10 := (minus (times (minus hm literalZero) hh1) (times literalOne hz))
  let d11 : ℂ[X] := h1
  let bd11 : ℕ := bh1
  have hd11 : BD d11 bd11 := hh1
  let d20 : ℂ[X] := (((m-0)*h2)-(2*z))
  let bd20 : ℕ := (max ((max dm 0)+bh2) (0+dz))
  have hd20 : BD d20 bd20 := (minus (times (minus hm literalZero) hh2) (times (number 2) hz))
  let d21 : ℂ[X] := (((m-1)*h2)-(1*z))
  let bd21 : ℕ := (max ((max dm 0)+bh2) (0+dz))
  have hd21 : BD d21 bd21 := (minus (times (minus hm literalOne) hh2) (times literalOne hz))
  let d22 : ℂ[X] := h2
  let bd22 : ℕ := bh2
  have hd22 : BD d22 bd22 := hh2
  let d30 : ℂ[X] := (((m-0)*h3)-(3*z))
  let bd30 : ℕ := (max ((max dm 0)+bh3) (0+dz))
  have hd30 : BD d30 bd30 := (minus (times (minus hm literalZero) hh3) (times (number 3) hz))
  let d31 : ℂ[X] := (((m-1)*h3)-(2*z))
  let bd31 : ℕ := (max ((max dm 0)+bh3) (0+dz))
  have hd31 : BD d31 bd31 := (minus (times (minus hm literalOne) hh3) (times (number 2) hz))
  let d32 : ℂ[X] := (((m-2)*h3)-(1*z))
  let bd32 : ℕ := (max ((max dm 0)+bh3) (0+dz))
  have hd32 : BD d32 bd32 := (minus (times (minus hm (number 2)) hh3) (times literalOne hz))
  let d33 : ℂ[X] := h3
  let bd33 : ℕ := bh3
  have hd33 : BD d33 bd33 := hh3
  let d40 : ℂ[X] := (((m-0)*h4)-(4*z))
  let bd40 : ℕ := (max ((max dm 0)+bh4) (0+dz))
  have hd40 : BD d40 bd40 := (minus (times (minus hm literalZero) hh4) (times (number 4) hz))
  let d41 : ℂ[X] := (((m-1)*h4)-(3*z))
  let bd41 : ℕ := (max ((max dm 0)+bh4) (0+dz))
  have hd41 : BD d41 bd41 := (minus (times (minus hm literalOne) hh4) (times (number 3) hz))
  let d42 : ℂ[X] := (((m-2)*h4)-(2*z))
  let bd42 : ℕ := (max ((max dm 0)+bh4) (0+dz))
  have hd42 : BD d42 bd42 := (minus (times (minus hm (number 2)) hh4) (times (number 2) hz))
  let d43 : ℂ[X] := (((m-3)*h4)-(1*z))
  let bd43 : ℕ := (max ((max dm 0)+bh4) (0+dz))
  have hd43 : BD d43 bd43 := (minus (times (minus hm (number 3)) hh4) (times literalOne hz))
  let d44 : ℂ[X] := h4
  let bd44 : ℕ := bh4
  have hd44 : BD d44 bd44 := hh4
  let d50 : ℂ[X] := (((m-0)*h5)-(5*z))
  let bd50 : ℕ := (max ((max dm 0)+bh5) (0+dz))
  have hd50 : BD d50 bd50 := (minus (times (minus hm literalZero) hh5) (times (number 5) hz))
  let d51 : ℂ[X] := (((m-1)*h5)-(4*z))
  let bd51 : ℕ := (max ((max dm 0)+bh5) (0+dz))
  have hd51 : BD d51 bd51 := (minus (times (minus hm literalOne) hh5) (times (number 4) hz))
  let d52 : ℂ[X] := (((m-2)*h5)-(3*z))
  let bd52 : ℕ := (max ((max dm 0)+bh5) (0+dz))
  have hd52 : BD d52 bd52 := (minus (times (minus hm (number 2)) hh5) (times (number 3) hz))
  let d53 : ℂ[X] := (((m-3)*h5)-(2*z))
  let bd53 : ℕ := (max ((max dm 0)+bh5) (0+dz))
  have hd53 : BD d53 bd53 := (minus (times (minus hm (number 3)) hh5) (times (number 2) hz))
  let d54 : ℂ[X] := (((m-4)*h5)-(1*z))
  let bd54 : ℕ := (max ((max dm 0)+bh5) (0+dz))
  have hd54 : BD d54 bd54 := (minus (times (minus hm (number 4)) hh5) (times literalOne hz))
  let d55 : ℂ[X] := h5
  let bd55 : ℕ := bh5
  have hd55 : BD d55 bd55 := hh5
  let n00 : ℂ[X] := 1
  let bn00 : ℕ := 0
  have hn00 : BD n00 bn00 := literalOne
  let n10 : ℂ[X] := ((h1*1)*n00)
  let bn10 : ℕ := ((bh1+0)+bn00)
  have hn10 : BD n10 bn10 := (times (times hh1 literalOne) hn00)
  let n11 : ℂ[X] := (((z*1)*n10)+((h1*d10)*n00))
  let bn11 : ℕ := (max ((dz+0)+bn10) ((bh1+bd10)+bn00))
  have hn11 : BD n11 bn11 := (plus (times (times hz literalOne) hn10) (times (times hh1 hd10) hn00))
  let n20 : ℂ[X] := ((h2*d11)*n10)
  let bn20 : ℕ := ((bh2+bd11)+bn10)
  have hn20 : BD n20 bn20 := (times (times hh2 hd11) hn10)
  let n21 : ℂ[X] := ((((h2*d20)*n11)+((((2*(m-1))*z)*1)*n20))+((((m-1)*h2)*(d11*d20))*n10))
  let bn21 : ℕ := (max (max ((bh2+bd20)+bn11) ((((0+(max dm 0))+dz)+0)+bn20)) ((((max dm 0)+bh2)+(bd11+bd20))+bn10))
  have hn21 : BD n21 bn21 := (plus (plus (times (times hh2 hd20) hn11) (times (times (times (times (number 2) (minus hm literalOne)) hz) literalOne) hn20)) (times (times (times (minus hm literalOne) hh2) (times hd11 hd20)) hn10))
  let n22 : ℂ[X] := (((z*1)*n21)+((h2*(d20*d21))*n11))
  let bn22 : ℕ := (max ((dz+0)+bn21) ((bh2+(bd20+bd21))+bn11))
  have hn22 : BD n22 bn22 := (plus (times (times hz literalOne) hn21) (times (times hh2 (times hd20 hd21)) hn11))
  let n30 : ℂ[X] := ((h3*(d21*d22))*n20)
  let bn30 : ℕ := ((bh3+(bd21+bd22))+bn20)
  have hn30 : BD n30 bn30 := (times (times hh3 (times hd21 hd22)) hn20)
  let n31 : ℂ[X] := ((((h3*(d22*d30))*n21)+((((3*(m-1))*z)*1)*n30))+((((m-1)*h3)*((d21*d22)*d30))*n20))
  let bn31 : ℕ := (max (max ((bh3+(bd22+bd30))+bn21) ((((0+(max dm 0))+dz)+0)+bn30)) ((((max dm 0)+bh3)+((bd21+bd22)+bd30))+bn20))
  have hn31 : BD n31 bn31 := (plus (plus (times (times hh3 (times hd22 hd30)) hn21) (times (times (times (times (number 3) (minus hm literalOne)) hz) literalOne) hn30)) (times (times (times (minus hm literalOne) hh3) (times (times hd21 hd22) hd30)) hn20))
  let n32 : ℂ[X] := ((((h3*(d30*d31))*n22)+((((2*(m-2))*z)*1)*n31))+((((m-2)*h3)*((d22*d30)*d31))*n21))
  let bn32 : ℕ := (max (max ((bh3+(bd30+bd31))+bn22) ((((0+(max dm 0))+dz)+0)+bn31)) ((((max dm 0)+bh3)+((bd22+bd30)+bd31))+bn21))
  have hn32 : BD n32 bn32 := (plus (plus (times (times hh3 (times hd30 hd31)) hn22) (times (times (times (times (number 2) (minus hm (number 2))) hz) literalOne) hn31)) (times (times (times (minus hm (number 2)) hh3) (times (times hd22 hd30) hd31)) hn21))
  let n33 : ℂ[X] := (((z*1)*n32)+((h3*((d30*d31)*d32))*n22))
  let bn33 : ℕ := (max ((dz+0)+bn32) ((bh3+((bd30+bd31)+bd32))+bn22))
  have hn33 : BD n33 bn33 := (plus (times (times hz literalOne) hn32) (times (times hh3 (times (times hd30 hd31) hd32)) hn22))
  let n40 : ℂ[X] := ((h4*((d31*d32)*d33))*n30)
  let bn40 : ℕ := ((bh4+((bd31+bd32)+bd33))+bn30)
  have hn40 : BD n40 bn40 := (times (times hh4 (times (times hd31 hd32) hd33)) hn30)
  let n41 : ℂ[X] := ((((h4*((d32*d33)*d40))*n31)+((((4*(m-1))*z)*1)*n40))+((((m-1)*h4)*(((d31*d32)*d33)*d40))*n30))
  let bn41 : ℕ := (max (max ((bh4+((bd32+bd33)+bd40))+bn31) ((((0+(max dm 0))+dz)+0)+bn40)) ((((max dm 0)+bh4)+(((bd31+bd32)+bd33)+bd40))+bn30))
  have hn41 : BD n41 bn41 := (plus (plus (times (times hh4 (times (times hd32 hd33) hd40)) hn31) (times (times (times (times (number 4) (minus hm literalOne)) hz) literalOne) hn40)) (times (times (times (minus hm literalOne) hh4) (times (times (times hd31 hd32) hd33) hd40)) hn30))
  let n42 : ℂ[X] := ((((h4*((d33*d40)*d41))*n32)+((((3*(m-2))*z)*1)*n41))+((((m-2)*h4)*(((d32*d33)*d40)*d41))*n31))
  let bn42 : ℕ := (max (max ((bh4+((bd33+bd40)+bd41))+bn32) ((((0+(max dm 0))+dz)+0)+bn41)) ((((max dm 0)+bh4)+(((bd32+bd33)+bd40)+bd41))+bn31))
  have hn42 : BD n42 bn42 := (plus (plus (times (times hh4 (times (times hd33 hd40) hd41)) hn32) (times (times (times (times (number 3) (minus hm (number 2))) hz) literalOne) hn41)) (times (times (times (minus hm (number 2)) hh4) (times (times (times hd32 hd33) hd40) hd41)) hn31))
  let n43 : ℂ[X] := ((((h4*((d40*d41)*d42))*n33)+((((2*(m-3))*z)*1)*n42))+((((m-3)*h4)*(((d33*d40)*d41)*d42))*n32))
  let bn43 : ℕ := (max (max ((bh4+((bd40+bd41)+bd42))+bn33) ((((0+(max dm 0))+dz)+0)+bn42)) ((((max dm 0)+bh4)+(((bd33+bd40)+bd41)+bd42))+bn32))
  have hn43 : BD n43 bn43 := (plus (plus (times (times hh4 (times (times hd40 hd41) hd42)) hn33) (times (times (times (times (number 2) (minus hm (number 3))) hz) literalOne) hn42)) (times (times (times (minus hm (number 3)) hh4) (times (times (times hd33 hd40) hd41) hd42)) hn32))
  let n44 : ℂ[X] := (((z*1)*n43)+((h4*(((d40*d41)*d42)*d43))*n33))
  let bn44 : ℕ := (max ((dz+0)+bn43) ((bh4+(((bd40+bd41)+bd42)+bd43))+bn33))
  have hn44 : BD n44 bn44 := (plus (times (times hz literalOne) hn43) (times (times hh4 (times (times (times hd40 hd41) hd42) hd43)) hn33))
  let n50 : ℂ[X] := ((h5*(((d41*d42)*d43)*d44))*n40)
  let bn50 : ℕ := ((bh5+(((bd41+bd42)+bd43)+bd44))+bn40)
  have hn50 : BD n50 bn50 := (times (times hh5 (times (times (times hd41 hd42) hd43) hd44)) hn40)
  let n51 : ℂ[X] := ((((h5*(((d42*d43)*d44)*d50))*n41)+((((5*(m-1))*z)*1)*n50))+((((m-1)*h5)*((((d41*d42)*d43)*d44)*d50))*n40))
  let bn51 : ℕ := (max (max ((bh5+(((bd42+bd43)+bd44)+bd50))+bn41) ((((0+(max dm 0))+dz)+0)+bn50)) ((((max dm 0)+bh5)+((((bd41+bd42)+bd43)+bd44)+bd50))+bn40))
  have hn51 : BD n51 bn51 := (plus (plus (times (times hh5 (times (times (times hd42 hd43) hd44) hd50)) hn41) (times (times (times (times (number 5) (minus hm literalOne)) hz) literalOne) hn50)) (times (times (times (minus hm literalOne) hh5) (times (times (times (times hd41 hd42) hd43) hd44) hd50)) hn40))
  let n52 : ℂ[X] := ((((h5*(((d43*d44)*d50)*d51))*n42)+((((4*(m-2))*z)*1)*n51))+((((m-2)*h5)*((((d42*d43)*d44)*d50)*d51))*n41))
  let bn52 : ℕ := (max (max ((bh5+(((bd43+bd44)+bd50)+bd51))+bn42) ((((0+(max dm 0))+dz)+0)+bn51)) ((((max dm 0)+bh5)+((((bd42+bd43)+bd44)+bd50)+bd51))+bn41))
  have hn52 : BD n52 bn52 := (plus (plus (times (times hh5 (times (times (times hd43 hd44) hd50) hd51)) hn42) (times (times (times (times (number 4) (minus hm (number 2))) hz) literalOne) hn51)) (times (times (times (minus hm (number 2)) hh5) (times (times (times (times hd42 hd43) hd44) hd50) hd51)) hn41))
  let n53 : ℂ[X] := ((((h5*(((d44*d50)*d51)*d52))*n43)+((((3*(m-3))*z)*1)*n52))+((((m-3)*h5)*((((d43*d44)*d50)*d51)*d52))*n42))
  let bn53 : ℕ := (max (max ((bh5+(((bd44+bd50)+bd51)+bd52))+bn43) ((((0+(max dm 0))+dz)+0)+bn52)) ((((max dm 0)+bh5)+((((bd43+bd44)+bd50)+bd51)+bd52))+bn42))
  have hn53 : BD n53 bn53 := (plus (plus (times (times hh5 (times (times (times hd44 hd50) hd51) hd52)) hn43) (times (times (times (times (number 3) (minus hm (number 3))) hz) literalOne) hn52)) (times (times (times (minus hm (number 3)) hh5) (times (times (times (times hd43 hd44) hd50) hd51) hd52)) hn42))
  let n54 : ℂ[X] := ((((h5*(((d50*d51)*d52)*d53))*n44)+((((2*(m-4))*z)*1)*n53))+((((m-4)*h5)*((((d44*d50)*d51)*d52)*d53))*n43))
  let bn54 : ℕ := (max (max ((bh5+(((bd50+bd51)+bd52)+bd53))+bn44) ((((0+(max dm 0))+dz)+0)+bn53)) ((((max dm 0)+bh5)+((((bd44+bd50)+bd51)+bd52)+bd53))+bn43))
  have hn54 : BD n54 bn54 := (plus (plus (times (times hh5 (times (times (times hd50 hd51) hd52) hd53)) hn44) (times (times (times (times (number 2) (minus hm (number 4))) hz) literalOne) hn53)) (times (times (times (minus hm (number 4)) hh5) (times (times (times (times hd44 hd50) hd51) hd52) hd53)) hn43))
  let n55 : ℂ[X] := (((z*1)*n54)+((h5*((((d50*d51)*d52)*d53)*d54))*n44))
  let bn55 : ℕ := (max ((dz+0)+bn54) ((bh5+((((bd50+bd51)+bd52)+bd53)+bd54))+bn44))
  have hn55 : BD n55 bn55 := (plus (times (times hz literalOne) hn54) (times (times hh5 (times (times (times (times hd50 hd51) hd52) hd53) hd54)) hn44))
  exact hn55

private theorem horner_bd (x : ℂ[X]) (c : Dim → ℂ[X]) {dx da : ℕ}
    (hx : BD x dx) (hc : ∀ i, BD (c i) da) : BD (horner x c) (10*dx+da) := by
  let v0 := c 10
  have h0 : BD v0 (0*dx+da) := by simpa [v0] using hc 10
  let v1 := c 9+x*v0
  have h1 : BD v1 (1*dx+da) := by
    have g := plus (hc 9) (times hx h0)
    exact g.trans (by omega)
  let v2 := c 8+x*v1
  have h2 : BD v2 (2*dx+da) := by
    have g := plus (hc 8) (times hx h1)
    exact g.trans (by omega)
  let v3 := c 7+x*v2
  have h3 : BD v3 (3*dx+da) := by
    have g := plus (hc 7) (times hx h2)
    exact g.trans (by omega)
  let v4 := c 6+x*v3
  have h4 : BD v4 (4*dx+da) := by
    have g := plus (hc 6) (times hx h3)
    exact g.trans (by omega)
  let v5 := c 5+x*v4
  have h5 : BD v5 (5*dx+da) := by
    have g := plus (hc 5) (times hx h4)
    exact g.trans (by omega)
  let v6 := c 4+x*v5
  have h6 : BD v6 (6*dx+da) := by
    have g := plus (hc 4) (times hx h5)
    exact g.trans (by omega)
  let v7 := c 3+x*v6
  have h7 : BD v7 (7*dx+da) := by
    have g := plus (hc 3) (times hx h6)
    exact g.trans (by omega)
  let v8 := c 2+x*v7
  have h8 : BD v8 (8*dx+da) := by
    have g := plus (hc 2) (times hx h7)
    exact g.trans (by omega)
  let v9 := c 1+x*v8
  have h9 : BD v9 (9*dx+da) := by
    have g := plus (hc 1) (times hx h8)
    exact g.trans (by omega)
  let v10 := c 0+x*v9
  have h10 : BD v10 (10*dx+da) := by
    have g := plus (hc 0) (times hx h9)
    exact g.trans (by omega)
  exact h10

private theorem value_bd (x y t : ℂ[X]) {dx dy dt : ℕ} (hx : BD x dx) (hy : BD y dy) (ht : BD t dt) :
    BD (value (fun a : ℤ => (a : ℂ[X])) x y t) (10*(dx+dy+dt)) := by
  have base (i j k : Dim) : BD (lookup raw i j k : ℂ[X]) 0 := by simp [BD]
  have byy (i k : Dim) := horner_bd y (fun j => (lookup raw i j k : ℂ[X])) hy (fun j => base i j k)
  have bxx (k : Dim) := horner_bd x _ hx (fun i => byy i k)
  have g := horner_bd t _ ht bxx
  exact g.trans (by omega)

private theorem difference_bd (x y t : ℂ[X]) {dx dy dt : ℕ}
    (hx : BD x dx) (hy : BD y dy) (ht : BD t dt) :
    BD (difference x y t) (max (forwardGrade dx dy (dx+dy+dt)) (5*dy+5*(dx+dy)+10*(dx+dy+dt))) := by
  let m := x+5
  let n := y+5
  let q := m*n
  have hm : BD m dx := (plus hx (number 5)).trans (by omega)
  have hn : BD n dy := (plus hy (number 5)).trans (by omega)
  have hq : BD q (dx+dy) := times hm hn
  have h5t : BD (5*t) dt := (times (number 5) ht).trans (by omega)
  have hv := value_bd x y (5*t) hx hy h5t
  have hh1 : BD (n-1) dy := (minus hn literalOne).trans (by omega)
  have hh2 : BD (n-2) dy := (minus hn (number 2)).trans (by omega)
  have hh3 : BD (n-3) dy := (minus hn (number 3)).trans (by omega)
  have hh4 : BD (n-4) dy := (minus hn (number 4)).trans (by omega)
  have hhor : BD (horizon n) (5*dy) :=
    (times (times (times (times hh4 hh3) hh2) hh1) hn).trans (by omega)
  have hp : BD (q*q*q*q*q) (5*(dx+dy)) := (times (times (times (times hq hq) hq) hq) hq).trans (by omega)
  have hfor := forward_bd m n (q*t) dx dy (dx+dy+dt) hm hn (times hq ht)
  have hleft : BD (9765625*forwardNumerator m n (q*t)) (forwardGrade dx dy (dx+dy+dt)) :=
    (times (number 9765625) hfor).trans (by omega)
  exact minus hleft (times (times hhor hp) hv)

theorem degree_m (m n z : ℂ) :
    (difference X (C n) (C z)).natDegree ≤ 15 := by
  exact difference_bd X (C n) (C z) (dx:=1) (dy:=0) (dt:=0)
    (by simp [BD]) (by simp [BD]) (by simp [BD])

theorem degree_n (m n z : ℂ) :
    (difference (C m) X (C z)).natDegree ≤ 20 := by
  exact difference_bd (C m) X (C z) (dx:=0) (dy:=1) (dt:=0)
    (by simp [BD]) (by simp [BD]) (by simp [BD])

theorem degree_z (m n z : ℂ) :
    (difference (C m) (C n) X).natDegree ≤ 15 := by
  exact difference_bd (C m) (C n) X (dx:=0) (dy:=0) (dt:=1)
    (by simp [BD]) (by simp [BD]) (by simp [BD])

end WastlundRankFiveDirect
