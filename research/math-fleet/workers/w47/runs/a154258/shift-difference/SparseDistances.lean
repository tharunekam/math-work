module
public import LeastGap98
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod

public section
namespace A154258.ShiftDifference

/-- The positive distances at which two admissible shifts can have that difference. -/
noncomputable def attainedUpTo (H : Nat) : Finset Nat := by
  classical
  exact (Finset.range (H+1)).filter fun d => 0<d ∧ Attained d

private theorem mem_attained {H d : Nat} :
    d∈attainedUpTo H ↔ d≤H ∧ 0<d ∧ Attained d := by
  classical
  simp only [attainedUpTo,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

private abbrev IndexPair (K : Nat) := Fin (2*K+1) × Fin (K+1)

private def rectValue {K : Nat} (i : IndexPair K) : Nat := shift i.1.val i.2.val

private def oriented {K : Nat} (i : IndexPair K × IndexPair K) : Nat :=
  rectValue i.2 - rectValue i.1

/-- Polynomial bound in the index cutoff, for a complete interval of distances. -/
theorem attained_bound (K H : Nat) (hk : 6≤K) (hh : H<Nat.fib (K-3)) :
    (attainedUpTo H).card ≤ ((2*K+1)*(K+1))^2 := by
  classical
  let all : Finset (IndexPair K × IndexPair K) := Finset.univ
  have subset : attainedUpTo H ⊆ all.image oriented := by
    intro d hd
    obtain ⟨le,pos,s,t,b,u,hs,hb,h⟩ := mem_attained.mp hd
    obtain ⟨x,y,z,w,hx,hz,g⟩ := finite_reduction K H d s t b u hk hh pos le hs hb h
    let a : IndexPair K := (⟨x,by have h' := hx.2.1; omega⟩,⟨y,by have h' := hx.2.2; omega⟩)
    let c : IndexPair K := (⟨z,by have h' := hz.2.1; omega⟩,⟨w,by have h' := hz.2.2; omega⟩)
    rcases g with g|g
    · refine Finset.mem_image.mpr ⟨(a,c),Finset.mem_univ _,?_⟩
      change shift z w - shift x y = d
      omega
    · refine Finset.mem_image.mpr ⟨(c,a),Finset.mem_univ _,?_⟩
      change shift x y - shift z w = d
      omega
  calc
    (attainedUpTo H).card ≤ (all.image oriented).card := Finset.card_le_card subset
    _ ≤ all.card := Finset.card_image_le
    _ = ((2*K+1)*(K+1))^2 := by simp [all,IndexPair,pow_two]

theorem fib_even_growth (j : Nat) : 2^j≤Nat.fib (2*j+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have eq : Nat.fib (2*(j+1)+2) = Nat.fib (2*j+2)+Nat.fib (2*j+3) := by
      rw [show 2*(j+1)+2=2*j+2+2 by omega]
      exact Nat.fib_add_two
    have mono := Nat.fib_mono (show 2*j+2≤2*j+3 by omega)
    rw [Nat.pow_succ,eq]
    omega

/-- The bound on the dyadic interval has a quartic numerator and exponential denominator. -/
theorem dyadic_attained_bound (j H : Nat) (hj : 0<j) (hh : H<2^j) :
    (attainedUpTo H).card ≤ ((4*j+11)*(2*j+6))^2 := by
  have lim : H<Nat.fib (2*j+5-3) := by
    rw [show 2*j+5-3=2*j+2 by omega]
    exact lt_of_lt_of_le hh (fib_even_growth j)
  have q := attained_bound (2*j+5) H (by omega) lim
  simpa only [show 2*(2*j+5)+1=4*j+11 by omega,show 2*j+5+1=2*j+6 by omega] using q

/-- The distances up to H whose progression of length L+1 may reuse a prime. -/
noncomputable def badSteps (L H : Nat) : Finset Nat := by
  classical
  exact (Finset.range (H+1)).filter fun d => 0<d ∧ ∃ k, 0<k ∧ k≤L ∧ Attained (k*d)

/-- Uniform bound for the spacings of all translates of a progression. -/
theorem bad_steps_bound (L H : Nat) :
    (badSteps L H).card ≤ L*(attainedUpTo (L*H)).card := by
  classical
  let pairs := (Finset.range L) ×ˢ attainedUpTo (L*H)
  let value (c : Nat × Nat) := c.2 / (c.1+1)
  have sub : badSteps L H ⊆ pairs.image value := by
    intro d hd
    have h := Finset.mem_filter.mp hd
    obtain ⟨dp,k,kp,kle,att⟩ := h.2
    have dle : d≤H := by have r := Finset.mem_range.mp h.1; omega
    have ea := (mem_attained (H:=L*H) (d:=k*d)).mpr
      ⟨Nat.mul_le_mul kle dle,Nat.mul_pos kp dp,att⟩
    apply Finset.mem_image.mpr
    refine ⟨(k-1,k*d),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),ea⟩,?_⟩
    dsimp [value]
    rw [show k-1+1=k by omega,Nat.mul_comm]
    exact Nat.mul_div_cancel _ kp
  calc
    (badSteps L H).card ≤ (pairs.image value).card := Finset.card_le_card sub
    _ ≤ pairs.card := Finset.card_image_le
    _ = L*(attainedUpTo (L*H)).card := by simp [pairs]

/-- A step outside the finite exceptional set prevents a shared summand at every two
distinct translates of the progression, regardless of its starting point. -/
theorem no_shared_progression {L H d n p i j s t b u : Nat}
    (hd : 0<d) (bound : d≤H) (good : d∉badSteps L H) (hij : i<j) (hjl : j≤L)
    (hs : Eligible s t) (hb : Eligible b u)
    (low : p+shift s t=n+i*d) (high : p+shift b u=n+j*d) : False := by
  classical
  let k := j-i
  have kp : 0<k := by dsimp [k]; omega
  have kl : k≤L := by dsimp [k]; omega
  have plus : i+k=j := by dsimp [k]; omega
  have mul : i*d+k*d=j*d := by rw [←Nat.add_mul,plus]
  have atn : Attained (k*d) := ⟨s,t,b,u,hs,hb,Or.inl (by omega)⟩
  apply good
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hd,k,kp,kl,atn⟩

#print axioms no_shared_progression
#print axioms attained_bound
#print axioms dyadic_attained_bound
#print axioms bad_steps_bound
end A154258.ShiftDifference
