prelude
import Init.Data.Int.Pow
import lemmas.SunParitySieveCell
import lemmas.SunGlobalOffsetInjection

namespace SunParitySieve
open SunSieveWindows

private theorem grid_cell {n A D α β : Nat} (ha : α=1 ∨ α=4) (hc : β=1 ∨ β=4) (h : α*9^(A+43)+β*25^(9*D+8)<n) :
    ∃ f : Bool → Fin 42 × Fin 9, (f false).2.val < (f true).2.val ∧
        ∀ t : Bool, let r := n-(α*9^(A+2+(f t).1.val)+β*25^(9*D+(f t).2.val))
                    0<r ∧ Survives r := by
  obtain ⟨d,e,he,good⟩ := SunParitySieve.two_columns ha hc h
  obtain ⟨i,hi⟩ := good d (Or.inl rfl)
  obtain ⟨j,hj⟩ := good e (Or.inr rfl)
  refine ⟨(fun t => if t then (j,e) else (i,d)),he,?_⟩
  intro t
  cases t
  · exact hi
  · exact hj

/-- A surviving residual is explicitly a difference from an odd-odd Sun offset.
A logarithmic cutoff in the first exponent makes all pairs distinct across
all rows and columns. The injection gives at least 2·I·J such residuals. -/
theorem count_of_injective_offsets {n A I J k α β : Nat} (ha : α=1 ∨ α=4) (hc : β=1 ∨ β=4)
    (hfit : α*9^(A+42*I+1)+β*25^(9*J-1) < n)
    (hrow : k+1≤2*(A+2)) (hcol : 9*J≤3^k)
    (hinj : ∀ {b b' d d' : Nat}, k+1≤2*b → k+1≤2*b' → d<3^k → d'<3^k →
        α*9^b+β*25^d=α*9^b'+β*25^d' → b=b' ∧ d=d') :
    ∃ F : (Fin I × Fin J × Bool) → Nat,
      (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ Survives (F x) ∧
        ∃ b d : Nat, A+2 ≤ b ∧ b ≤ A+42*I+1 ∧ d<9*J ∧ n=F x+α*9^b+β*25^d := by
  have cells (i : Fin I) (j : Fin J) : α*9^(A+42*i.val+43)+β*25^(9*j.val+8)<n := by
    have hb := Nat.pow_le_pow_right (by decide : 0<9)
      (by have := i.isLt; omega : A+42*i.val+43 ≤ A+42*I+1)
    have hd := Nat.pow_le_pow_right (by decide : 0<25)
      (by have := j.isLt; omega : 9*j.val+8 ≤ 9*J-1)
    have hh := Nat.add_le_add (Nat.mul_le_mul_left α hb) (Nat.mul_le_mul_left β hd)
    exact Nat.lt_of_le_of_lt hh hfit
  let f i j := Classical.choose (grid_cell ha hc (cells i j))
  have facts i j := Classical.choose_spec (grid_cell ha hc (cells i j))
  let b (x : Fin I × Fin J × Bool) := A+42*x.1.val+2+(f x.1 x.2.1 x.2.2).1.val
  let d (x : Fin I × Fin J × Bool) := 9*x.2.1.val+(f x.1 x.2.1 x.2.2).2.val
  let F x := n-(α*9^(b x)+β*25^(d x))
  have good x : 0<F x ∧ Survives (F x) := (facts _ _).2 x.2.2
  have hbnd x : A+2≤b x ∧ b x≤A+42*I+1 := by
    dsimp only [b]; have := x.1.isLt; have := (f x.1 x.2.1 x.2.2).1.isLt; omega
  have hdnd x : d x<9*J := by
    dsimp only [d]; have := x.2.1.isLt; have := (f x.1 x.2.1 x.2.2).2.isLt; omega
  have eqn x : n=F x+α*9^(b x)+β*25^(d x) := by
    have := (good x).1; dsimp only [F] at *; omega
  refine ⟨F,?_, fun x => ⟨(good x).1,(good x).2,b x,d x,(hbnd x).1,(hbnd x).2,hdnd x,eqn x⟩⟩
  rintro ⟨i,j,t⟩ ⟨i',j',t'⟩ h
  let x : Fin I × Fin J × Bool := (i,j,t)
  let y : Fin I × Fin J × Bool := (i',j',t')
  have eq : α*9^(b x)+β*25^(d x)=α*9^(b y)+β*25^(d y) := by
    have hfx := eqn x; have hfy := eqn y
    change F x=F y at h
    omega
  obtain ⟨hbe,hde⟩ := hinj
    (by have := (hbnd x).1; omega : k+1≤2*b x)
    (by have := (hbnd y).1; omega : k+1≤2*b y)
    (Nat.lt_of_lt_of_le (hdnd x) hcol) (Nat.lt_of_lt_of_le (hdnd y) hcol) eq
  dsimp only [b,d,x,y] at hbe hde
  have ii : i=i' := Fin.ext (by
    have := (f i j t).1.isLt; have := (f i' j' t').1.isLt; omega)
  have jj : j=j' := Fin.ext (by
    have := (f i j t).2.isLt; have := (f i' j' t').2.isLt; omega)
  subst i'; subst j'
  have sep : (f i j false).2.val < (f i j true).2.val := (facts i j).1
  cases t <;> cases t' <;> first | rfl | omega

private theorem mixed_injective {k b b' d d' : Nat}
    (hb : k+1≤2*b) (hb' : k+1≤2*b') (hd : d<3^k) (hd' : d'<3^k)
    (H : 4*9^b+25^d=4*9^b'+25^d') : b=b' ∧ d=d' := by
  have zero {z : Nat} (hz : k+1≤2*z) : (4*9^z)%3^(k+1)=0 := by
    rw [Nat.mul_mod]
    have hz0 : (3^2)^z%3^(k+1)=0 := by
      rw [←Nat.pow_mul]
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ hz)
    change (4 % 3^(k+1) * ((3^2)^z % 3^(k+1))) % 3^(k+1) = 0
    rw [hz0, Nat.mul_zero, Nat.zero_mod]
  have red := congrArg (fun a : Nat => a%3^(k+1)) H
  rw [Nat.add_mod,zero hb,Nat.zero_add,Nat.mod_mod,Nat.add_mod,zero hb',Nat.zero_add,Nat.mod_mod] at red
  have same := SunOffsetInjection.exponent_injective hd hd' red
  subst d'
  have bp₄ := Nat.add_right_cancel H
  have bp : 9^b=9^b' := by omega
  exact ⟨(Nat.pow_right_inj (by decide : 1<9)).mp bp,rfl⟩


private theorem scaled_injective {k b b' d d' α β : Nat}
    (shape : (α=4 ∧ β=4) ∨ (α=4 ∧ β=1) ∨ (α=1 ∧ β=1))
    (hb : k+1≤2*b) (hb' : k+1≤2*b') (hd : d<3^k) (hd' : d'<3^k)
    (h : α*9^b+β*25^d=α*9^b'+β*25^d') : b=b' ∧ d=d' := by
  rcases shape with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact SunOffsetInjection.offset_injective hb hb' hd hd' (by omega)
  · exact mixed_injective hb hb' hd hd' (by simpa using h)
  · exact SunOffsetInjection.offset_injective hb hb' hd hd' (by simpa using h)

private theorem scaled_six {n t α β : Nat}
    (shape : (α=4 ∧ β=4) ∨ (α=4 ∧ β=1) ∨ (α=1 ∧ β=1))
    (h : (α+β)*9^(43*t+1)<n) :
    ∃ F : (Fin t × Fin (3*t) × Bool) → Nat,
      (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ Survives (F x) ∧
        ∃ b d : Nat, t+2≤b ∧ b≤43*t+1 ∧ d<27*t ∧ n=F x+α*9^b+β*25^d := by
  have grow : ∀ m : Nat, 3*m≤9^m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ]
      have hpos : 0<9^m := Nat.pow_pos (by decide)
      omega
  have hd : 25^(9*(3*t)-1) ≤ 9^(43*t+1) := by
    calc
      25^(9*(3*t)-1) ≤ 25^(27*t) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (25^27)^t := Nat.pow_mul ..
      _ ≤ (9^43)^t := Nat.pow_le_pow_left (by decide : 25^27≤9^43) t
      _ = 9^(43*t) := (Nat.pow_mul ..).symm
      _ ≤ 9^(43*t+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have col : 9*(3*t)≤3^(2*t+2) := by
    rw [Nat.pow_add,Nat.pow_mul]
    have aux := grow t
    change 9*(3*t)≤9^t*9
    omega
  have row : 2*t+2+1≤2*(t+2) := by omega
  have base : t+42*t+1=43*t+1 := by omega
  have small : 9*(3*t)=27*t := by omega
  have ha : α=1 ∨ α=4 := by rcases shape with h|h|h <;> omega
  have hc : β=1 ∨ β=4 := by rcases shape with h|h|h <;> omega
  have hfit : α*9^(t+42*t+1)+β*25^(9*(3*t)-1)<n := by
    rw [base]
    rw [Nat.add_mul] at h
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left β hd) _) h
  obtain ⟨F,inj,rep⟩ := count_of_injective_offsets
    (n:=n) (A:=t) (I:=t) (J:=3*t) (k:=2*t+2) (α:=α) (β:=β)
    ha hc hfit row col (scaled_injective shape)
  exact ⟨F,inj,by simpa only [base,small] using rep⟩


private theorem square_mod_four (p e : Nat) (h : p%4=1) : p^e%4=1 := by
  rw [Nat.pow_mod,h,Nat.one_pow]

/-- Six times t squared distinct survivors whose two allowed restricted squares leave
a positive residual equal to one modulo four, at every input not divisible by four. -/
theorem parity_six_square {n t : Nat} (hc : n%4≠0) (h : 8*9^(43*t+1)<n) :
    ∃ a c : Nat, a≤1 ∧ c≤1 ∧
      ∃ F : (Fin t × Fin (3*t) × Bool) → Nat,
        (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ (F x)%4=1 ∧ Survives (F x) ∧
          ∃ b d : Nat, t+2≤b ∧ b≤43*t+1 ∧ d<27*t ∧
            n=F x+4^a*9^b+4^c*25^d := by
  have dispatch {a c α β : Nat} (haeq : 4^a=α) (hceq : 4^c=β)
      (shape : (α=4 ∧ β=4) ∨ (α=4 ∧ β=1) ∨ (α=1 ∧ β=1))
      (mod_ok : ∀ r : Nat, (r+α+β)%4=n%4 → r%4=1) :
      ∃ F : (Fin t × Fin (3*t) × Bool) → Nat,
        (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ (F x)%4=1 ∧ Survives (F x) ∧
          ∃ b d : Nat, t+2≤b ∧ b≤43*t+1 ∧ d<27*t ∧ n=F x+4^a*9^b+4^c*25^d := by
    have hcoef : α+β≤8 := by rcases shape with v|v|v <;> omega
    obtain ⟨F,inj,rows⟩ := scaled_six shape
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hcoef) h)
    refine ⟨F,inj,?_⟩
    intro x
    obtain ⟨pos,surv,b,d,hb,hh,hd,eq⟩ := rows x
    have pow9 := square_mod_four 9 b (by decide)
    have pow25 := square_mod_four 25 d (by decide)
    have mod9 : (α*9^b)%4=α%4 := by rw [Nat.mul_mod,pow9,Nat.mul_one,Nat.mod_mod]
    have mod25 : (β*25^d)%4=β%4 := by rw [Nat.mul_mod,pow25,Nat.mul_one,Nat.mod_mod]
    have hm : (F x+α+β)%4=n%4 := by omega
    exact ⟨pos,mod_ok _ hm,surv,b,d,hb,hh,hd,by simpa only [haeq,hceq] using eq⟩
  have hclass : n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hclass with h₁|h₂|h₃
  · exact ⟨1,1,by decide,by decide,dispatch (a:=1) (c:=1) (α:=4) (β:=4) rfl rfl (Or.inl ⟨rfl,rfl⟩) (by intro r h; omega)⟩
  · exact ⟨1,0,by decide,by decide,dispatch (a:=1) (c:=0) (α:=4) (β:=1) rfl rfl (Or.inr (Or.inl ⟨rfl,rfl⟩)) (by intro r h; omega)⟩
  · exact ⟨0,0,by decide,by decide,dispatch (a:=0) (c:=0) (α:=1) (β:=1) rfl rfl (Or.inr (Or.inr ⟨rfl,rfl⟩)) (by intro r h; omega)⟩

end SunParitySieve
