prelude
import lemmas.SunParitySieveCell

namespace SunParitySieve
open SunSieveWindows

/-- If the input is not one modulo three, every second exponent is available. -/
private theorem every_column {n A d α β : Nat}
    (ha : α=1 ∨ α=4) (hc : β=1 ∨ β=4) (h3 : n%3≠1)
    (fit : α*9^(A+43)+β*25^d<n) :
    ∃ i : Fin 42, let r := n-(α*9^(A+2+i.val)+β*25^d); 0<r ∧ Survives r := by
  let v := β*25^d
  obtain ⟨i,hi,free⟩ := scaled_escape (n-v) α (A+2) ha
  let u := α*9^(A+2+i)
  let r := n-(u+v)
  have cap : u≤α*9^(A+43) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hpos : 0<r := by dsimp [r,v]; omega
  have hn : n=r+u+v := by dsimp only [r] at *; omega
  refine ⟨⟨i,hi⟩,hpos,?_⟩
  change Survives r
  constructor
  · left
    intro hdvd
    have hr := Nat.mod_eq_zero_of_dvd hdvd
    have h9 : 9^(A+2+i)%3=0 := by
      rw [show A+2+i=2+(A+i) by omega,Nat.pow_add,Nat.mul_mod]
      simp
    have h25 : 25^d%3=1 := by rw [Nat.pow_mod,show 25%3=1 by decide,Nat.one_pow]
    have hu : u%3=0 := by simp [u,Nat.mul_mod,h9]
    have hv : v%3=1 := by
      dsimp [v]
      rw [Nat.mul_mod,h25,Nat.mul_one,Nat.mod_mod]
      rcases hc with rfl|rfl <;> decide
    apply h3
    omega
  · intro pc hpc hp
    apply free pc hpc
    change u%pc.1=(n-v)%pc.1
    have eq : n-v=u+r := by omega
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd hp,Nat.add_zero,Nat.mod_mod]

/-- A choice of one surviving row for every one of the 27t second exponents in
each of t row blocks detects 27t² distinct residuals at a fixed input. -/
theorem many_at_shape {n t α β : Nat}
    (shape : (α=4 ∧ β=4) ∨ (α=4 ∧ β=1) ∨ (α=1 ∧ β=1))
    (hinj : ∀ {k b b' d d' : Nat}, k+1≤2*b → k+1≤2*b' → d<3^k → d'<3^k →
      α*9^b+β*25^d=α*9^b'+β*25^d' → b=b' ∧ d=d')
    (h3 : n%3≠1) (h : 8*9^(43*t+1)<n) :
    ∃ F : (Fin t × Fin (27*t)) → Nat,
      (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ Survives (F x) ∧
        ∃ b : Nat, t+2≤b ∧ b≤43*t+1 ∧ n=F x+α*9^b+β*25^x.2.val := by
  have ha : α=1 ∨ α=4 := by rcases shape with v|v|v <;> omega
  have hc : β=1 ∨ β=4 := by rcases shape with v|v|v <;> omega
  have hcoef : α+β≤8 := by rcases shape with v|v|v <;> omega
  have ycap : 25^(27*t) ≤ 9^(43*t+1) := by
    calc
      25^(27*t) = (25^27)^t := Nat.pow_mul ..
      _ ≤ (9^43)^t := Nat.pow_le_pow_left (by decide : 25^27≤9^43) t
      _ = 9^(43*t) := (Nat.pow_mul ..).symm
      _ ≤ 9^(43*t+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have fit (x : Fin t × Fin (27*t)) :
      α*9^(t+42*x.1.val+43)+β*25^x.2.val<n := by
    have hu := Nat.pow_le_pow_right (by decide : 0<9)
      (show t+42*x.1.val+43≤43*t+1 by have := x.1.isLt; omega)
    have hv := Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0<25) (Nat.le_of_lt x.2.isLt)) ycap
    have hs := Nat.add_le_add (Nat.mul_le_mul_left α hu) (Nat.mul_le_mul_left β hv)
    rw [←Nat.add_mul] at hs
    exact Nat.lt_of_le_of_lt (Nat.le_trans hs (Nat.mul_le_mul_right _ hcoef)) h
  let i x := Classical.choose (every_column ha hc h3 (fit x))
  let b (x : Fin t × Fin (27*t)) := t+42*x.1.val+2+(i x).val
  let F (x : Fin t × Fin (27*t)) := n-(α*9^(b x)+β*25^x.2.val)
  have spec x : 0<F x ∧ Survives (F x) := Classical.choose_spec (every_column ha hc h3 (fit x))
  have bounds x : t+2≤b x ∧ b x≤43*t+1 := by
    dsimp only [b]; have := x.1.isLt; have := (i x).isLt; omega
  have eqn x : n=F x+α*9^(b x)+β*25^x.2.val := by
    have := (spec x).1; dsimp only [F] at *; omega
  refine ⟨F,?_,fun x => ⟨(spec x).1,(spec x).2,b x,(bounds x).1,(bounds x).2,eqn x⟩⟩
  have grow : ∀ m : Nat, 3*m≤9^m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ]
      have hpos : 0<9^m := Nat.pow_pos (by decide)
      omega
  have col : 27*t≤3^(2*t+2) := by
    rw [Nat.pow_add,Nat.pow_mul]
    have aux := grow t
    change 27*t≤9^t*9
    omega
  rintro ⟨i₁,d₁⟩ ⟨i₂,d₂⟩ hf
  let x := (i₁,d₁)
  let y := (i₂,d₂)
  have he : α*9^(b x)+β*25^d₁.val=α*9^(b y)+β*25^d₂.val := by
    have hx := eqn x; have hy := eqn y
    change F x=F y at hf
    change n=F x+α*9^(b x)+β*25^d₁.val at hx
    change n=F y+α*9^(b y)+β*25^d₂.val at hy
    omega
  obtain ⟨hb,hd⟩ := hinj (k:=2*t+2)
    (by have := (bounds x).1; omega) (by have := (bounds y).1; omega)
    (Nat.lt_of_lt_of_le d₁.isLt col) (Nat.lt_of_lt_of_le d₂.isLt col) he
  have deq : d₁=d₂ := Fin.ext hd
  have beq : i₁=i₂ := Fin.ext (by
    dsimp only [b,x,y] at hb
    have := (i x).isLt; have := (i y).isLt
    have hx := (i (i₁,d₁)).isLt
    have hy := (i (i₂,d₂)).isLt
    omega)
  cases deq; cases beq
  rfl

theorem parity_many_of_injective {n t : Nat} (h_injective : ∀ {k b b' d d' α β : Nat},
      ((α=4 ∧ β=4) ∨ (α=4 ∧ β=1) ∨ (α=1 ∧ β=1)) →
      k+1≤2*b → k+1≤2*b' → d<3^k → d'<3^k →
      α*9^b+β*25^d=α*9^b'+β*25^d' → b=b' ∧ d=d') (hc : n%4≠0) (h3 : n%3≠1)
    (h : 8*9^(43*t+1)<n) :
    ∃ a c : Nat, a≤1 ∧ c≤1 ∧
      ∃ F : (Fin t × Fin (27*t)) → Nat,
        (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ (F x)%4=1 ∧ Survives (F x) ∧
          ∃ b : Nat, t+2≤b ∧ b≤43*t+1 ∧
            n=F x+4^a*9^b+4^c*25^x.2.val := by
  have dispatch {a c α β : Nat} (haeq : 4^a=α) (hceq : 4^c=β)
      (shape : (α=4 ∧ β=4) ∨ (α=4 ∧ β=1) ∨ (α=1 ∧ β=1))
      (mod_ok : ∀ r : Nat, (r+α+β)%4=n%4 → r%4=1) :
      ∃ F : (Fin t × Fin (27*t)) → Nat,
        (∀ x y, F x=F y → x=y) ∧ ∀ x, 0<F x ∧ (F x)%4=1 ∧ Survives (F x) ∧
          ∃ b : Nat, t+2≤b ∧ b≤43*t+1 ∧ n=F x+4^a*9^b+4^c*25^x.2.val := by
    obtain ⟨F,inj,rows⟩ := many_at_shape shape (h_injective shape) h3 h
    refine ⟨F,inj,?_⟩
    intro x
    obtain ⟨hp,hs,b,lo,hi,eq⟩ := rows x
    have p9 : 9^b%4=1 := by rw [Nat.pow_mod,show 9%4=1 by decide,Nat.one_pow]
    have p25 : 25^x.2.val%4=1 := by rw [Nat.pow_mod,show 25%4=1 by decide,Nat.one_pow]
    have hm9 : (α*9^b)%4=α%4 := by rw [Nat.mul_mod,p9,Nat.mul_one,Nat.mod_mod]
    have hm25 : (β*25^x.2.val)%4=β%4 := by rw [Nat.mul_mod,p25,Nat.mul_one,Nat.mod_mod]
    have hm : (F x+α+β)%4=n%4 := by omega
    exact ⟨hp,mod_ok _ hm,hs,b,lo,hi,by simpa only [haeq,hceq] using eq⟩
  have hclass : n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rcases hclass with h₁|h₂|h₃
  · exact ⟨1,1,by decide,by decide,dispatch (a:=1) (c:=1) (α:=4) (β:=4) rfl rfl (Or.inl ⟨rfl,rfl⟩) (by intro r hm; omega)⟩
  · exact ⟨1,0,by decide,by decide,dispatch (a:=1) (c:=0) (α:=4) (β:=1) rfl rfl (Or.inr (Or.inl ⟨rfl,rfl⟩)) (by intro r hm; omega)⟩
  · exact ⟨0,0,by decide,by decide,dispatch (a:=0) (c:=0) (α:=1) (β:=1) rfl rfl (Or.inr (Or.inr ⟨rfl,rfl⟩)) (by intro r hm; omega)⟩

end SunParitySieve
