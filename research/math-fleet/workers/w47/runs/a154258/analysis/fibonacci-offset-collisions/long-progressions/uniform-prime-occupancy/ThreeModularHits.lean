import FibonacciDeterminants

namespace A154258.ProgressionOccupancy

/-- Collinearity of three increasing indices forces the final gap to be exactly one. -/
theorem consecutive_last_of_zero {i a c : ℕ} (ha : 0<a) (hc : 0<c)
    (hz : triangle (row i) (row (i+a)) (row (i+a+c))=0) : c=1 := by
  rw [triangle_formula] at hz
  have z := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (by decide))
  have fp : 0<Nat.fib c := Nat.fib_pos.mpr (by omega)
  by_cases one : a=1
  · subst a
    have m := Nat.fib_mono (show 1≤1+c by omega)
    norm_num only [pow_one,Nat.fib_one,Nat.cast_one,neg_one_mul] at z
    omega
  have ap : 0<Nat.fib a := Nat.fib_pos.mpr (by omega)
  have left : 1≤Nat.fib (a-1) := Nat.fib_pos.mpr (by omega)
  by_contra cn
  have right : 2≤Nat.fib (c+1) := Nat.fib_mono (show 3≤c+1 by omega)
  have sum := Nat.fib_add (a-1) c
  rw [show a-1+c+1=a+c by omega,show a-1+1=a by omega] at sum
  have e1 := Nat.mul_le_mul_right (Nat.fib c) left
  have e2 := Nat.mul_le_mul_left (Nat.fib a) right
  have mag : |(-1:ℤ)^a|=1 := by simp
  have bound : (-1:ℤ)^a≤1 := (le_abs_self _).trans mag.le
  have upper := mul_le_mul_of_nonneg_right bound (show 0≤(Nat.fib c:ℤ) by positivity)
  omega

private theorem pair_bound {i j b : ℕ} (ij : i≤j) (jb : j≤b) :
    |det (row i) (row j)| ≤ (Nat.fib b:ℤ) := by
  let k := j-i
  have e : i+k=j := by dsimp [k]; omega
  have a := minor i k
  rw [e] at a
  rw [a,abs_mul,abs_pow]
  have lim : Nat.fib k≤Nat.fib b := Nat.fib_mono (by dsimp [k]; omega)
  simpa using lim

theorem triangle_bound {i j k b : ℕ} (hij : i≤j) (hjk : j≤k) (hkb : k≤b) :
    |triangle (row i) (row j) (row k)|≤3*(Nat.fib b:ℤ) := by
  have area (p q r : Point) : triangle p q r=det q r-det p r+det p q := by
    dsimp [triangle,minus,det]
    ring
  rw [area]
  obtain ⟨l1,r1⟩ := abs_le.mp (pair_bound hij (hjk.trans hkb))
  obtain ⟨l2,r2⟩ := abs_le.mp (pair_bound hjk hkb)
  obtain ⟨l3,r3⟩ := abs_le.mp (pair_bound (hij.trans hjk) hkb)
  exact abs_le.mpr ⟨by omega,by omega⟩

private theorem small_multiple_zero {d : ℕ} {v : ℤ} (dv : (d:ℤ)∣v) (small : |v|<(d:ℤ)) : v=0 := by
  obtain ⟨k,rfl⟩ := dv
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤(d:ℤ))] at small
  by_contra nz
  have kn : k≠0 := by rintro rfl; simp at nz
  have kp : 0<|k| := abs_pos.mpr kn
  have lb := mul_le_mul_of_nonneg_left (show (1:ℤ)≤|k| by omega) (show (0:ℤ)≤(d:ℤ) by positivity)
  omega

/-- At most three hits of any given residue in a block shorter than the modulus scale. -/
theorem no_four_same {s d i j k l b : ℕ} (ij : i<j) (jk : j<k)
    (kl : k<l) (last : l≤b) (scale : 3*Nat.fib b<d)
    (atJ : (d:ℤ)∣(Nat.fib (s+j):ℤ)-(Nat.fib (s+i):ℤ))
    (atK : (d:ℤ)∣(Nat.fib (s+k):ℤ)-(Nat.fib (s+i):ℤ))
    (atL : (d:ℤ)∣(Nat.fib (s+l):ℤ)-(Nat.fib (s+i):ℤ)) : False := by
  have dj : (d:ℤ) ∣ dot (row j) (Nat.fib s) (Nat.fib (s+1)) - dot (row i) (Nat.fib s) (Nat.fib (s+1)) := by
    simpa only [coordinates] using atJ
  have zero (h : ℕ) (jh : j<h) (hb : h≤b)
      (div : (d:ℤ)∣(Nat.fib (s+h):ℤ)-(Nat.fib (s+i):ℤ)) : h=j+1 := by
    have dh : (d:ℤ) ∣ dot (row h) (Nat.fib s) (Nat.fib (s+1)) - dot (row i) (Nat.fib s) (Nat.fib (s+1)) := by
      simpa only [coordinates] using div
    have zz := small_multiple_zero (divisor_of_three_equal _ _ _ dj dh)
      ((triangle_bound ij.le jh.le hb).trans_lt (show 3*(Nat.fib b:ℤ)<(d:ℤ) by exact_mod_cast scale))
    have gap := consecutive_last_of_zero (i:=i) (a:=j-i) (c:=h-j) (by omega) (by omega)
      (by simpa only [show i+(j-i)=j by omega,show j+(h-j)=h by omega] using zz)
    omega
  have hk := zero k jk (by omega) atK
  have hl := zero l (by omega) last atL
  omega

#print axioms consecutive_last_of_zero
#print axioms triangle_bound
#print axioms no_four_same
end A154258.ProgressionOccupancy
