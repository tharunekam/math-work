import FleetHelpers.IntegerBlocks

namespace FleetHelpers.AllResiduesScalar
open Finset FleetHelpers.IntegerBlocks FleetHelpers.IntegerSink
variable {B : Type*} [Fintype B] [DecidableEq B]

theorem separated (g : B→ℤ) (p : B) : g p+(∑ b∈univ.erase p,g b)=∑ b,g b := by
  simpa only [add_comm] using sum_erase_add (univ : Finset B) g (mem_univ p)

theorem split_two (g : B→ℤ) {p q : B} (dif : q≠p) :
    g p+g q+(∑ b∈(univ.erase p).erase q,g b)=∑ b,g b := by
  have hq : q∈(univ : Finset B).erase p := by simp [dif]
  have a := sum_erase_add (univ.erase p) g hq
  linarith only [a,separated g p]

/-- Losing a colour by merging small parts only decreases the block cost. -/
theorem merge (q x y : ℤ) (hx : 0≤x) (hy : 0≤y) (h : x+y≤2*q) :
    blockCost q (x+y)≤blockCost q x+blockCost q y := by
  have a := mul_nonneg (mul_nonneg hx hy) (by omega : 0≤2*q-(x+y))
  unfold blockCost
  nlinarith only [a]

theorem merge_all (q : ℤ) (qn : 0≤q) (b : B→ℤ) (s : Finset B) (lo : ∀ j,0≤b j) :
    (∑ j∈s,b j)≤q → blockCost q (∑ j∈s,b j)≤∑ j∈s,blockCost q (b j) := by
  induction s using Finset.induction_on with
  | empty => simp [blockCost]
  | insert j s hj ih =>
    simp only [sum_insert hj]
    intro cap
    have pos := sum_nonneg (s:=s) (fun k _=>lo k)
    have tail := ih (by linarith only [cap,lo j])
    exact (merge q (b j) _ (lo j) pos (by omega)).trans (add_le_add_right tail _)

/-- The falling integer cubic x³−x is odd and monotone on the integers. -/
theorem cubic_pair (a b : ℤ) (h : 0≤a+b) : 0≤a^3-a+(b^3-b) := by
  by_cases z : a+b=0
  · obtain rfl : b= -a := by omega
    ring_nf
    decide
  · have u := mul_nonneg (by omega : 0≤a+b-1) (by omega : 0≤a+b+1)
    have pos : 0<a^2-a*b+b^2 := by nlinarith only [u,sq_nonneg (a-b)]
    have nn := mul_nonneg h (by omega : 0≤a^2-a*b+b^2-1)
    linarith only [nn]

theorem one_small (q a z : ℤ) (h : 0≤z) (rem : z≤q-a-1) (an : 0≤a) (qn : 0≤q) :
    z*((a+1)*(q+a+1))≤blockCost q z := by
  have uv := mul_le_mul (by omega : a+1≤q-z) (by omega : q+a+1≤2*q-z)
    (by omega : 0≤q+a+1) (by omega : 0≤q-z)
  have prod := mul_le_mul_of_nonneg_left uv h
  unfold blockCost
  linarith only [prod]

theorem lone (q t a : ℤ) (qn : 1≤q) (tn : 0≤t) (tr : t≤2) (an : 0≤a)
    (al : a≤q-1) (order : a=0 ∨ 3≤q) :
    t*(q^2-1)≤blockCost q (q+a)+(2*q-t-a)*((a+1)*(q+a+1)) := by
  have step := mul_nonneg (by omega : 0≤2-t)
    (show 0≤q*(q+a+1)+a^2+2*a by positivity)
  have final : 0≤a*(q*(q+a+1)-4*a-5) := by
    rcases order with ha|hq
    · simp [ha]
    · have up := mul_nonneg (by omega : 0≤q-3) (by omega : 0≤q+a+1)
      exact mul_nonneg an (by nlinarith only [up,al,qn])
  unfold blockCost
  nlinarith only [step,final]

theorem two (q t A B T E : ℤ) (hn : 0≤t) (tg : T=A+B+t) (hi : 0≤A+B)
    (cut : potential T≤3*E) :
    t*(q^2-1) ≤ 3*E+blockCost q (q+A)+blockCost q (q+B)+blockCost q (q-T) := by
  have p := cubic_pair A B hi
  simp only [potential,max_eq_left (by omega : 0≤T)] at cut
  subst T
  unfold blockCost
  linarith only [p,cut]

/-- With q=ceil(n/3), t=3q−n, and any number of colour classes, the
balanced partition gives a lower bound on the combined discrete cost. -/
theorem charge (q t : ℤ) (qn : 1≤q) (tn : 0≤t) (tr : t≤2) (b : B→ℤ)
    (lo : ∀ j,0≤b j) (total : ∑ j,b j=3*q-t)
    (other : ∀ p : B,∃ j,j≠p)
    (E : ℤ) (en : 0≤E)
    (cut : ∀ p j : B,j≠p→2*q≤b p+b j→potential (q+b p+b j-(3*q-t))≤3*E) :
    t*(q^2-1)≤3*E+∑ j,blockCost q (b j) := by
  classical
  by_cases twoBig : ∃ p j : B,j≠p ∧ 2*q≤b p+b j
  · obtain ⟨p,j,ne,big⟩ := twoBig
    let S := ((univ : Finset B).erase p).erase j
    have rest : b p+b j+(∑ i∈S,b i)=3*q-t := (split_two b ne).trans total
    let T := b p+b j-2*q+t
    have sz : (∑ i∈S,b i)=q-T := by dsimp [T]; omega
    have joined := merge_all q (by omega) b S lo (by omega)
    rw [sz] at joined
    have a := two q t (b p-q) (b j-q) T E tn (by dsimp [T]; ring) (by omega)
      (by convert cut p j ne big using 2 <;> dsimp [T] <;> omega)
    rw [show q+(b p-q)=b p by ring,show q+(b j-q)=b j by ring] at a
    have w := split_two (fun i=>blockCost q (b i)) ne
    change blockCost q (b p)+blockCost q (b j)+(∑ i∈S,blockCost q (b i))=_ at w
    linarith only [a,joined,w]
  · push Not at twoBig
    by_cases existsBig : ∃ p,q≤b p
    · obtain ⟨p,big⟩ := existsBig
      let a := b p-q
      have an : 0≤a := by dsimp [a]; omega
      let S := (univ : Finset B).erase p
      have small (j : B) (hj : j∈S) : b j≤q-a-1 := by
        have h := twoBig p j (ne_of_mem_erase hj)
        dsimp [a]; omega
      obtain ⟨j,ne⟩ := other p
      have al : a≤q-1 := by have sm := small j (by simpa [S] using ne); have zj := lo j; omega
      have rem : b p+(∑ j∈S,b j)=3*q-t := (separated b p).trans total
      have rest : (∑ j∈S,b j)=2*q-t-a := by dsimp [a]; omega
      have order : a=0 ∨ 3≤q := by
        by_contra! h
        have empty : (∑ j∈S,b j)=0 := sum_eq_zero fun j hj=>by
          have bound := small j hj
          have z := lo j
          omega
        omega
      have each := sum_le_sum (s:=S) (fun j hj=>one_small q a (b j) (lo j) (small j hj) an (by omega))
      rw [← sum_mul,rest] at each
      have co := lone q t a qn tn tr an al order
      rw [show q+a=b p by dsimp [a]; ring] at co
      have parts := separated (fun i=>blockCost q (b i)) p
      change blockCost q (b p)+(∑ i∈S,blockCost q (b i))=_ at parts
      linarith only [en,each,co,parts]
    · push Not at existsBig
      have prog (j : B) : b j*(q+1)≤blockCost q (b j) := by
        have h := one_small q 0 (b j) (lo j) (by have c := existsBig j; omega) le_rfl (by omega)
        simpa only [zero_add,one_mul,add_zero] using h
      have z := sum_le_sum (s:=univ) (fun j _=>prog j)
      rw [← sum_mul,total] at z
      have u := mul_nonneg (by omega : 0≤3-t) (show 0≤q^2+q by positivity)
      linarith only [en,z,u]

#print axioms charge
end FleetHelpers.AllResiduesScalar
