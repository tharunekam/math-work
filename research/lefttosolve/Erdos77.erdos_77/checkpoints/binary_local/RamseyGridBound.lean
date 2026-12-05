import RamseyGridOverlap
import RamseyGridVariance
import RamseyGridDensity
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos77Grid

open Finset

def errorBase (t : ℕ) := t*(4*2^((t+1)/2))

private theorem pair_power {j t : ℕ} (le : j≤t) :
    2^(j.choose 2)≤(2^((t+1)/2))^j := by
  have ar:=Nat.mul_le_mul_left j (show j-1≤2*((t+1)/2) by omega)
  have flip : j*(2*((t+1)/2))=2*(((t+1)/2)*j) := by ring
  rw [flip] at ar
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.choose_two_right]
  omega

private theorem linear_exponential (t : ℕ) : t≤4*2^(t/4) := by
  have grow (s : ℕ) : s+1≤2^s := by
    induction s with
    | zero => decide
    | succ s ih => rw [Nat.pow_succ];omega
  have h:=grow (t/4)
  omega

/-- Large overlaps cost at most four choices per shared site. For small
overlaps the saved correlation exponent absorbs the binomial factor. -/
theorem weighted_choose {j t : ℕ} (le : j≤t) :
    t.choose j*2^(j.choose 2)≤(4*2^((t+1)/2))^j := by
  by_cases big:t≤2*j
  · have c : t.choose j≤4^j := by
      calc
        _ ≤ 2^t := Nat.choose_le_two_pow t j
        _ ≤ 2^(2*j) := Nat.pow_le_pow_right (by decide) big
        _ = 4^j := by rw [Nat.pow_mul]
    simpa only [Nat.mul_pow] using Nat.mul_le_mul c (pair_power le)
  · have ex : t/4+(j+1)/2≤(t+1)/2 := by omega
    have cap : t*2^((j+1)/2)≤4*2^((t+1)/2) := by
      calc
        _ ≤ (4*2^(t/4))*2^((j+1)/2) := Nat.mul_le_mul_right _ (linear_exponential t)
        _ = 4*2^(t/4+(j+1)/2) := by rw [Nat.pow_add,Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide) ex)
    calc
      _ ≤ t^j*(2^((j+1)/2))^j := Nat.mul_le_mul (Nat.choose_le_pow t j) (pair_power (Nat.le_refl j))
      _ = (t*2^((j+1)/2))^j := (Nat.mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left cap j

private theorem geometric_upper (A L n : ℕ) (small : 2*A≤L) :
    (∑i∈range (n+1),A^i*L^(n-i))≤2*L^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have factor : (∑i∈range (n+1),A^(i+1)*L^((n+1)-(i+1)))=
        A*(∑i∈range (n+1),A^i*L^(n-i)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Nat.add_sub_add_right,Nat.pow_succ];ring
    rw [factor,Nat.pow_zero,Nat.one_mul,Nat.sub_zero,Nat.pow_succ]
    have h:=Nat.mul_le_mul_left A ih
    have cap:=Nat.mul_le_mul_right (L^n) small
    nlinarith only [h,cap]

private theorem row_excess {N M t : ℕ} (P : Transversal N M t) (enough : 2≤t) :
    (∑Q : Transversal N M t,(2^((sites Q)∩(sites P)).card.choose 2-1)) ≤
      (errorBase t)^2*(∑i∈range (t-2+1),(errorBase t)^i*(N*M)^(t-2-i)) := by
  classical
  let f (Q : Transversal N M t):=((sites Q)∩(sites P)).card
  let live:=univ.filter (fun Q=>2≤f Q)
  let w (j : ℕ):=2^((j+2).choose 2)-1
  have all (Q : Transversal N M t) : f Q≤t := by
    dsimp only [f]
    exact (card_le_card inter_subset_left).trans_eq (sites_card Q)
  have truncate : (∑Q : Transversal N M t,(2^(f Q).choose 2-1))=∑Q∈live,w (f Q-2) := by
    dsimp only [live]
    rw [sum_filter]
    apply sum_congr rfl
    intro Q _
    by_cases two : 2≤f Q
    · rw [if_pos two];dsimp only [w];rw [Nat.sub_add_cancel two]
    · rw [if_neg two,Nat.choose_eq_zero_of_lt (by omega : f Q<2)];decide
  have maps (Q) (_ : Q∈live) : f Q-2∈range (t-2+1) := by
    have h:=all Q
    simpa only [mem_range] using (show f Q-2<t-2+1 by omega)
  calc
    _ = ∑Q∈live,w (f Q-2) := truncate
    _ = ∑i∈range (t-2+1),∑Q∈live.filter (fun Q=>f Q-2=i),w i :=
      (sum_fiberwise_of_maps_to' maps w).symm
    _ ≤ ∑i∈range (t-2+1),(errorBase t)^(i+2)*(N*M)^(t-2-i) := by
      apply sum_le_sum
      intro i hi
      let j:=i+2
      have jt:j≤t:=by have z:=mem_range.mp hi;dsimp only [j];omega
      let F:=live.filter (fun Q=>f Q-2=i)
      have sub : F⊆univ.filter (fun Q:Transversal N M t=>j≤((sites Q)∩(sites P)).card) := by
        intro Q hQ
        obtain ⟨active,index⟩:=mem_filter.mp hQ
        have low:2≤f Q:=(mem_filter.mp active).2
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        change i+2≤f Q
        omega
      have cap:F.card≤t.choose j*(t^j*(N*M)^(t-j)) := (card_le_card sub).trans (overlap_tail P t j)
      have weight : t.choose j*w i≤(4*2^((t+1)/2))^j :=
        (Nat.mul_le_mul_left (t.choose j) (Nat.sub_le _ _)).trans (weighted_choose jt)
      calc
        (∑_Q∈F,w i)=F.card*w i := by simp
        _ ≤ (t.choose j*(t^j*(N*M)^(t-j)))*w i := Nat.mul_le_mul_right _ cap
        _ = (t^j*(N*M)^(t-j))*(t.choose j*w i) := by ring
        _ ≤ (t^j*(N*M)^(t-j))*(4*2^((t+1)/2))^j := Nat.mul_le_mul_left _ weight
        _ = (errorBase t)^(i+2)*(N*M)^(t-2-i) := by
          rw [show t-j=t-2-i by dsimp only [j];omega]
          dsimp only [j,errorBase];simp only [Nat.mul_pow];ring
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Nat.pow_add];ring

/-- Uniform finite missed-completion bound. The left-hand count is the
number of all fresh edge colorings having no red transversal. -/
theorem missed_grid_bound (N M t : ℕ) (enough : 2≤t) (rN : t≤N) (rM : t≤M)
    (bigN : 2*t.choose 2≤N) (bigM : 2*t.choose 2≤M) (small : 2*errorBase t≤N*M) :
    ((freshEdges N M).powerset.filter (fun A=>hits N M t A=0)).card*(N*M)^2≤
      8*2^(freshEdges N M).card*(errorBase t)^2 := by
  classical
  let A:=errorBase t
  let L:=N*M
  let T:=N.descFactorial t*M.descFactorial t
  let Z:=2^(freshEdges N M).card
  let miss:=((freshEdges N M).powerset.filter (fun C=>hits N M t C=0)).card
  have npos : 0<N:=by omega
  have mpos : 0<M:=by omega
  have lpos : 0<L:=Nat.mul_pos npos mpos
  have density : L^t≤4*T:=transversal_density N M t npos mpos rN rM bigN bigM
  have tp : 0<T:=by have p : 0<L^t:=Nat.pow_pos lpos;omega
  have moment : excess N M t≤T*(2*A^2*L^(t-2)) := by
    have part (P : Transversal N M t) :
        (∑Q : Transversal N M t,2^((sites P)∩(sites Q)).card.choose 2-1)≤2*A^2*L^(t-2) := by
      have h:=row_excess P enough
      have g:=Nat.mul_le_mul_left (A^2) (geometric_upper A L (t-2) small)
      simp_rw [inter_comm (sites P)] 
      exact h.trans (g.trans_eq (by ring))
    have total:=sum_le_sum (s:=univ) (fun P _=>part P)
    simpa only [excess,sum_const,card_univ,Transversal,Fintype.card_prod,Fintype.card_embedding_eq,
      Fintype.card_fin,nsmul_eq_mul] using total
  have basic : miss*T^2≤Z*excess N M t := missed_completions N M t
  have joint := basic.trans (Nat.mul_le_mul_left Z moment)
  have cancel : miss*T≤Z*(2*A^2*L^(t-2)) := by
    apply Nat.le_of_mul_le_mul_left (c:=T) _ tp
    calc
      T*(miss*T)=miss*T^2 := by ring
      _ ≤ Z*(T*(2*A^2*L^(t-2))) := joint
      _ = T*(Z*(2*A^2*L^(t-2))) := by ring
  have largeScaled:=Nat.mul_le_mul_left miss density
  have errorScaled:=Nat.mul_le_mul_left 4 cancel
  have factor : L^t=L^(t-2)*L^2 := by rw [←Nat.pow_add,show t-2+2=t by omega]
  rw [factor] at largeScaled
  apply Nat.le_of_mul_le_mul_left (c:=L^(t-2)) _ (Nat.pow_pos lpos)
  change L^(t-2)*(miss*L^2)≤L^(t-2)*(8*Z*A^2)
  nlinarith only [largeScaled,errorScaled]

end Erdos77Grid

#print axioms Erdos77Grid.weighted_choose
#print axioms Erdos77Grid.missed_grid_bound
