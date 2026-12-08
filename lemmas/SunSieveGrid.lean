prelude
import Init.Data.Int.Pow
import lemmas.SunSieveWindows

namespace SunSieveWindows

private theorem grid_cell {n A D : Nat} (h : 9^(A+43)+25^(9*D+8)<n) :
    ∃ f : Bool → Fin 42 × Fin 9, (f false).2.val < (f true).2.val ∧
        ∀ t : Bool, let r := n-(9^(A+2+(f t).1.val)+25^(9*D+(f t).2.val))
                    0<r ∧ Survives r := by
  obtain ⟨d,e,he,good⟩ := two_columns h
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
theorem count_of_injective_offsets {n A I J k : Nat}
    (hfit : 9^(A+42*I+1)+25^(9*J-1) < n)
    (hrow : k+1≤2*(A+2)) (hcol : 9*J≤3^k)
    (hinj : ∀ {b b' d d' : Nat}, k+1≤2*b → k+1≤2*b' → d<3^k → d'<3^k →
        9^b+25^d=9^b'+25^d' → b=b' ∧ d=d') :
    ∃ F : (Fin I × Fin J × Bool) → Nat,
      (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ Survives (F x) ∧
        ∃ b d : Nat, A+2 ≤ b ∧ b ≤ A+42*I+1 ∧ d<9*J ∧ n=F x+9^b+25^d := by
  have cells (i : Fin I) (j : Fin J) : 9^(A+42*i.val+43)+25^(9*j.val+8)<n := by
    have hb := Nat.pow_le_pow_right (by decide : 0<9)
      (by have := i.isLt; omega : A+42*i.val+43 ≤ A+42*I+1)
    have hd := Nat.pow_le_pow_right (by decide : 0<25)
      (by have := j.isLt; omega : 9*j.val+8 ≤ 9*J-1)
    omega
  let f i j := Classical.choose (grid_cell (cells i j))
  have facts i j := Classical.choose_spec (grid_cell (cells i j))
  let b (x : Fin I × Fin J × Bool) := A+42*x.1.val+2+(f x.1 x.2.1 x.2.2).1.val
  let d (x : Fin I × Fin J × Bool) := 9*x.2.1.val+(f x.1 x.2.1 x.2.2).2.val
  let F x := n-(9^(b x)+25^(d x))
  have good x : 0<F x ∧ Survives (F x) := (facts _ _).2 x.2.2
  have hbnd x : A+2≤b x ∧ b x≤A+42*I+1 := by
    dsimp only [b]; have := x.1.isLt; have := (f x.1 x.2.1 x.2.2).1.isLt; omega
  have hdnd x : d x<9*J := by
    dsimp only [d]; have := x.2.1.isLt; have := (f x.1 x.2.1 x.2.2).2.isLt; omega
  have eqn x : n=F x+9^(b x)+25^(d x) := by
    have := (good x).1; dsimp only [F] at *; omega
  refine ⟨F,?_, fun x => ⟨(good x).1,(good x).2,b x,d x,(hbnd x).1,(hbnd x).2,hdnd x,eqn x⟩⟩
  rintro ⟨i,j,t⟩ ⟨i',j',t'⟩ h
  let x : Fin I × Fin J × Bool := (i,j,t)
  let y : Fin I × Fin J × Bool := (i',j',t')
  have eq : 9^(b x)+25^(d x)=9^(b y)+25^(d y) := by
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

#print axioms count_of_injective_offsets
end SunSieveWindows
