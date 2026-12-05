prelude
import Init.Data.Nat.Lemmas
import Init.Omega
import Init.RCases

namespace A401119.FourSubmasks

private theorem pow_step (n : Nat) : 2^(n+1) = 2*2^n := by
  rw [Nat.pow_succ, Nat.mul_comm]

private theorem power_shape (m i : Nat) (hm : 4 ≤ m) (hi : i < m) :
    2^i ≤ 2^(m-2) ∨ 2^i = 2*2^(m-2) := by
  by_cases h : i ≤ m-2
  · exact Or.inl (Nat.pow_le_pow_right (by decide) h)
  · right
    have : i = (m-2)+1 := by omega
    rw [this, pow_step]

private theorem parity (i : Nat) : 2^i=1 ∨ (2^i)%2=0 := by
  cases i with
  | zero => left; rfl
  | succ j => right; rw [pow_step]; omega

private theorem small_or_wrap {x y n : Nat} (hy : y<n) (hx : x<2*n)
    (h : x%n=y%n) : x=y ∨ x=y+n := by
  rw [Nat.mod_eq_of_lt hy] at h
  by_cases hs : x<n
  · left; rwa [Nat.mod_eq_of_lt hs] at h
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- After Frobenius exponent rotation, these are precisely the four tests
for the submasks 0,H,A,H+A of j=H+A. Only H gives a trace exponent,
at i=m-1. All four assertions hold beyond the odd coprime application. -/
theorem four_tests (m e i : Nat) (hm : 4 ≤ m) (he : 2 ≤ e) (hem : e < m) (hi : i < m) :
    let H := 2^(m-2)
    let A := 2^(e-2)
    let W := 2^((2*e-2)%m)
    let T := 2^i
    let M := 4*H-1
    (T ≠ 3*H-A) ∧ ((T=2*H) ↔ i=m-1) ∧
    ((W+1)%M ≠ (H+2*A+T)%M) ∧ ((W+1)%M ≠ (2*H+A+T)%M) := by
  dsimp only
  let H := 2^(m-2)
  let A := 2^(e-2)
  let t := 2^i
  let g := (2*e-2)%m
  let w := 2^g
  change t ≠ 3*H-A ∧ (t=2*H ↔ i=m-1) ∧
    (w+1)%(4*H-1) ≠ (H+2*A+t)%(4*H-1) ∧
    (w+1)%(4*H-1) ≠ (2*H+A+t)%(4*H-1)
  have hp (a b : Nat) (h : a ≤ b) : 2^a ≤ 2^b := Nat.pow_le_pow_right (by decide) h
  have hH : 4 ≤ H := hp 2 (m-2) (by omega)
  have hA : 0 < A := Nat.pow_pos (by decide)
  have hA2 : 2*A ≤ H := by
    dsimp only [A,H]
    rw [←pow_step]
    exact hp _ _ (by omega)
  have ht : 0<t := Nat.pow_pos (by decide)
  have hw : 0<w := Nat.pow_pos (by decide)
  have hg : g<m := Nat.mod_lt _ (by omega)
  have hts : t≤H ∨ t=2*H := power_shape m i hm hi
  have hws : w≤H ∨ w=2*H := power_shape m g hm hg
  have hstep : 2*H=2^(m-1) := by
    dsimp only [H]; rw [←pow_step]; congr 1; omega
  have hge : g ≠ e-2 := by
    dsimp only [g]
    by_cases h : 2*e-2 < m
    · rw [Nat.mod_eq_of_lt h]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hwA : w ≠ A := fun eq =>
    hge ((Nat.pow_right_inj (by decide : 1<2)).mp eq)
  have hwbad (hh : 2*A=H) : w≠2*H := by
    have hah : (e-2)+1=m-2 := by
      apply (Nat.pow_right_inj (by decide : 1<2)).mp
      simpa only [pow_step] using hh
    have hgm : g=m-4 := by
      dsimp only [g]
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hstep]
    intro q
    have hx : g=m-1 := (Nat.pow_right_inj (by decide : 1<2)).mp q
    omega
  have hHeven : H%2=0 := by
    rcases parity (m-2) with heq | hev
    · change H=1 at heq; omega
    · exact hev
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [hstep]; exact Nat.pow_right_inj (by decide)
  · intro heq
    have hx := small_or_wrap (x:=H+2*A+t) (y:=w+1) (n:=4*H-1)
      (by omega) (by omega) heq.symm
    have ex : H+2*A+t=w+1 := by omega
    have hwe : w%2=0 := by
      rcases parity g with hw1 | hh
      · change w=1 at hw1; omega
      · exact hh
    have ht1 : t=1 := by
      rcases parity i with ht1 | hte
      · exact ht1
      · change t%2=0 at hte; omega
    exact hwbad (by omega) (by omega)
  · intro heq
    have hx := small_or_wrap (x:=2*H+A+t) (y:=w+1) (n:=4*H-1)
      (by omega) (by omega) heq.symm
    exact hwA (by omega)

private theorem rotation (m r : Nat) :
    2^(m+r) % (2^m-1) = 2^r % (2^m-1) := by
  have pos : 0<2^m := Nat.pow_pos (by decide)
  have hs : 2^m=(2^m-1)+1 := by omega
  rw [Nat.pow_add]
  calc
    2^m*2^r % (2^m-1) = (((2^m-1)+1)*2^r)%(2^m-1) := by
      exact congrArg (fun z => z*2^r%(2^m-1)) hs
    _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_add_mod]

private theorem add_mod_congr {x y u v n : Nat}
    (h1 : x%n=y%n) (h2 : u%n=v%n) : (x+u)%n=(y+v)%n :=
  (Nat.add_mod_eq_add_mod_right u h1).trans (Nat.add_mod_eq_add_mod_left y h2)

private theorem cancel_mod {x y a M : Nat} (ha : a ≤ M)
    (h : (x+a)%M=(y+a)%M) : x%M=y%M := by
  have h' := Nat.add_mod_eq_add_mod_right (M-a) h
  have hx : x+a+(M-a) = x+M := by omega
  have hy : y+a+(M-a) = y+M := by omega
  simpa only [hx,hy,Nat.add_mod_right] using h'

theorem rotations (m e : Nat) (hm : 4≤m) (he : 2≤e) (hem : e<m) :
    let H:=2^(m-2)
    let A:=2^(e-2)
    let W:=2^((2*e-2)%m)
    let modulus:=4*H-1
    (H*2^e)%modulus = A%modulus ∧ (A*2^e)%modulus = W%modulus := by
  dsimp only
  have hQ : 4*2^(m-2)=2^m := by
    have h : m=(m-2)+1+1 := by omega
    calc 4*2^(m-2) = 2^((m-2)+1+1) := by rw [pow_step,pow_step]; omega
         _ = 2^m := congrArg (2^·) h.symm
  rw [hQ,←Nat.pow_add,←Nat.pow_add]
  constructor
  · have h : m-2+e = m+(e-2) := by omega
    rw [h,rotation]
  · have h : e-2+e=2*e-2 := by omega
    rw [h]
    by_cases low : 2*e-2<m
    · rw [Nat.mod_eq_of_lt low]
    · have g : (2*e-2)%m=(2*e-2)-m := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [g]
      have hz : m+(2*e-2-m)=2*e-2 := by omega
      simpa only [hz] using rotation m (2*e-2-m)

/-- Raw cyclic-exponent form of the four Lucas terms. A hit means precisely
that 2^i+j+l−1−l·2^e vanishes modulo 2^m−1. -/
theorem raw_hits (m e i : Nat) (hm : 4≤m) (he : 2≤e) (hem : e<m) (hi : i<m) :
    let H:=2^(m-2)
    let A:=2^(e-2)
    let T:=2^i
    let M:=4*H-1
    let hit:=fun l : Nat => (T+(H+A)+l)%M = (1+l*2^e)%M
    ¬hit 0 ∧ (hit H ↔ i=m-1) ∧ ¬hit A ∧ ¬hit (H+A) := by
  let H:=2^(m-2)
  let A:=2^(e-2)
  let W:=2^((2*e-2)%m)
  let T:=2^i
  let M:=4*H-1
  let hit:=fun l : Nat => (T+(H+A)+l)%M = (1+l*2^e)%M
  change ¬hit 0 ∧ (hit H ↔ i=m-1) ∧ ¬hit A ∧ ¬hit (H+A)
  have hH : 4≤H := by
    change 2^2 ≤ 2^(m-2)
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have hA : 0<A := Nat.pow_pos (by decide)
  have hA2 : 2*A≤H := by
    dsimp only [A,H]; rw [←pow_step]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have hT : 0<T := Nat.pow_pos (by decide)
  have hTs : T≤H ∨ T=2*H := power_shape _ _ hm hi
  obtain ⟨_,hh,ha,hha⟩ := four_tests m e i hm he hem hi
  change (T=2*H ↔ i=m-1) at hh
  change (W+1)%M ≠ (H+2*A+T)%M at ha
  change (W+1)%M ≠ (2*H+A+T)%M at hha
  obtain ⟨rH,rA⟩ := rotations m e hm he hem
  change (H*2^e)%M=A%M at rH
  change (A*2^e)%M=W%M at rA
  have mod_formula : M=4*H-1 := rfl
  refine ⟨?_,?_,?_,?_⟩
  · intro test
    change (T+(H+A)+0)%M = (1+0*2^e)%M at test
    simp only [Nat.add_zero,Nat.zero_mul] at test
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at test
    omega
  · change ((T+(H+A)+H)%M = (1+H*2^e)%M) ↔ _
    rw [Nat.add_mod_eq_add_mod_left 1 rH,←hh]
    constructor
    · intro test
      have hx := small_or_wrap (x:=T+(H+A)+H) (y:=1+A) (n:=M)
        (by omega) (by omega) test
      omega
    · intro eq
      have add : T+(H+A)+H=(1+A)+M := by omega
      rw [add,Nat.add_mod_right]
  · intro test
    change (T+(H+A)+A)%M=(1+A*2^e)%M at test
    rw [Nat.add_mod_eq_add_mod_left 1 rA] at test
    have left : T+(H+A)+A = H+2*A+T := by omega
    rw [left,Nat.add_comm 1 W] at test
    exact ha test.symm
  · intro test
    change (T+(H+A)+(H+A))%M=(1+(H+A)*2^e)%M at test
    have both := add_mod_congr rH rA
    rw [Nat.add_mul, Nat.add_mod_eq_add_mod_left 1 both] at test
    have right : 1+(A+W)=(W+1)+A := by omega
    have left : T+(H+A)+(H+A)=(2*H+A+T)+A := by omega
    rw [right,left] at test
    exact hha (cancel_mod (by omega) test.symm)

end A401119.FourSubmasks

#print axioms A401119.FourSubmasks.four_tests

#print axioms A401119.FourSubmasks.raw_hits
