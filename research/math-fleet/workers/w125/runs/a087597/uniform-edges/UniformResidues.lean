import Init

namespace A087597.W125.UniformEdges

def upperJump (r : Int) : Int := (5*r*r)%9

def lowerJump (r j : Int) : Int := (-5*(3*j-r)*(3*j+3-r))%9

private theorem mul_mod_congr (a b a' b' : Int) (ha : a%9=a'%9) (hb : b%9=b'%9) :
    (a*b)%9=(a'*b')%9 := by
  rw [Int.mul_emod,Int.mul_emod a' b',ha,hb]

private theorem residues_preserved (r j : Int) :
    upperJump r = upperJump (r%9) ∧ lowerJump r j = lowerJump (r%9) (j%3) := by
  have hr : r%9=(r%9)%9 := by omega
  have ha : (3*j-r)%9=(3*(j%3)-r%9)%9 := by omega
  have hb : (3*j+3-r)%9=(3*(j%3)+3-r%9)%9 := by omega
  constructor
  · exact mul_mod_congr _ _ _ _ (mul_mod_congr _ _ _ _ rfl hr) hr
  · exact mul_mod_congr _ _ _ _ (mul_mod_congr _ _ _ _ rfl ha) hb

def allowed (r j : Int) : Prop :=
  upperJump r=2 ∧
  ((lowerJump r j=1 ∧ ((r%9=2 ∧ j%3=0) ∨ (r%9=7 ∧ j%3=2))) ∨
   (lowerJump r j=4 ∧ ((r%9=2 ∧ j%3=2) ∨ (r%9=7 ∧ j%3=0))))

instance (r j : Int) : Decidable (allowed r j) := by
  unfold allowed
  infer_instance

private theorem finite_table : ∀ (r : Fin 9) (j : Fin 3),
    (r.val : Int)%3 ≠ 0 → upperJump r.val < 5 → lowerJump r.val j.val < 5 →
    allowed r.val j.val := by decide

/-- Every pair of integer slope and seed parameters satisfying the two
endpoint congruences and decimal jump bounds lies in one of four classes. -/
theorem directed_residues (r j : Int) (hu : r%3 ≠ 0)
    (hi : upperJump r < 5) (lo : lowerJump r j < 5) : allowed r j := by
  obtain ⟨hhi,hlo⟩ := residues_preserved r j
  let ri : Fin 9 := ⟨(r%9).toNat,by omega⟩
  let ji : Fin 3 := ⟨(j%3).toNat,by omega⟩
  have hr : (ri.val : Int)=r%9 := by dsimp [ri]; omega
  have hj : (ji.val : Int)=j%3 := by dsimp [ji]; omega
  have hs := finite_table ri ji
  rw [hr,hj] at hs
  have form := hs (by omega) (by omega) (by omega)
  unfold allowed at form ⊢
  rw [← hhi,← hlo] at form
  simpa only [Int.emod_emod] using form

/-- Specialize the two cleared, exact H2 endpoint equations. Positive decimal
jumps at least five have already been excluded by the alternating-word argument. -/
theorem from_endpoints (r j p s h l lower upper : Int) (hu : r%3 ≠ 0)
    (hp : p%9=1) (hs : s%9=1)
    (hLower : 0 ≤ lower ∧ lower < 5) (hUpper : 0 ≤ upper ∧ upper < 5)
    (top : r*r=2*p*s*(9*h+upper))
    (bottom : (3*j-r)*(3*j+3-r)=18*l-2*p*lower) :
    upper=2 ∧
    ((lower=1 ∧ ((r%9=2 ∧ j%3=0) ∨ (r%9=7 ∧ j%3=2))) ∨
     (lower=4 ∧ ((r%9=2 ∧ j%3=2) ∨ (r%9=7 ∧ j%3=0)))) := by
  have hp2 : (2*p)%9=2%9 := by omega
  have hps : (2*p*s)%9=2%9 := by
    simpa only [Int.mul_one] using mul_mod_congr (2*p) s 2 1 hp2 (by omega)
  have ht : (r*r)%9=(2*upper)%9 := by
    rw [top]
    exact mul_mod_congr _ _ _ _ hps (by omega)
  have hb0 : (2*p*lower)%9=(2*lower)%9 := mul_mod_congr _ _ _ _ hp2 rfl
  have hb : ((3*j-r)*(3*j+3-r))%9=(-2*lower)%9 := by rw [bottom]; omega
  have ht' := mul_mod_congr 5 (r*r) 5 (2*upper) rfl ht
  have hb' := mul_mod_congr (-5) ((3*j-r)*(3*j+3-r)) (-5) (-2*lower) rfl hb
  have eu : upperJump r=upper := by unfold upperJump; rw [Int.mul_assoc]; omega
  have el : lowerJump r j=lower := by unfold lowerJump; rw [Int.mul_assoc]; omega
  have result := directed_residues r j hu (by omega) (by omega)
  unfold allowed at result
  simpa only [eu,el] using result

def jump (a b : Nat) : Nat := ((a : Int) - (b : Int)).natAbs

private theorem signed_step (a b c : Nat) (h : jump a b=c) :
    (b : Int)=a+c ∨ (b : Int)=a-c := by
  unfold jump at h
  omega

/-- A closed walk with constant, nonzero absolute step has even length. -/
theorem closed_width_even (f : Nat → Nat) (w c : Nat) (hc : 0<c)
    (step : ∀ n, jump (f n) (f (n+1))=c) (close : f w=f 0) : w%2=0 := by
  have lift (n : Nat) : ∃ z : Int, (f n : Int)=(f 0 : Int)+(c : Int)*z ∧ z%2=(n : Int)%2 := by
    induction n with
    | zero => exact ⟨0,by simp,by decide⟩
    | succ n ih =>
      obtain ⟨z,hz,hp⟩ := ih
      rcases signed_step _ _ _ (step n) with h|h
      · refine ⟨z+1,?_,by omega⟩
        rw [Int.mul_add,Int.mul_one]
        omega
      · refine ⟨z-1,?_,by omega⟩
        rw [Int.mul_sub,Int.mul_one]
        omega
  obtain ⟨z,hz,hp⟩ := lift w
  rw [close] at hz
  have hm : (c : Int)*z=0 := by omega
  have cz : (c : Int)≠0 := by omega
  rcases Int.mul_eq_zero.mp hm with h|h <;> omega

/-- With digits at most nine, a fixed gap of at least five forces 2-periodicity. -/
theorem large_jump_two_periodic (f : Nat → Nat) (c : Nat) (hc : 5≤c)
    (digits : ∀ n, f n<10) (step : ∀ n, jump (f n) (f (n+1))=c) :
    ∀ n, f (n+2)=f n := by
  intro n
  have h₀:=digits n
  have h₁:=digits (n+1)
  have h₂:=digits (n+2)
  have next := signed_step _ _ _ (step (n+1))
  have phase : n+1+1=n+2 := by omega
  rw [phase] at next
  rcases signed_step _ _ _ (step n) with h|h <;> rcases next with h'|h' <;> omega

/-- A fixed jump of four using three distinct digits is confined to one of
the two displayed three-vertex paths. -/
theorem four_jump_alphabet (f : Nat → Nat) (digits : ∀ n, f n<10)
    (step : ∀ n, jump (f n) (f (n+1))=4)
    (three : ∃ i j k, f i≠f j ∧ f i≠f k ∧ f j≠f k) :
    (∀ n, f n=0 ∨ f n=4 ∨ f n=8) ∨ (∀ n, f n=1 ∨ f n=5 ∨ f n=9) := by
  have same (n : Nat) : f n%4=f 0%4 := by
    induction n with
    | zero => rfl
    | succ n ih => rcases signed_step _ _ _ (step n) with h|h <;> omega
  obtain ⟨i,j,k,hi,hj,hk⟩ := three
  have si:=same i
  have sj:=same j
  have sk:=same k
  have bi:=digits i
  have bj:=digits j
  have bk:=digits k
  by_cases hz : f 0%4=0
  · left; intro n; have := same n; have := digits n; omega
  · right; intro n; have := same n; have := digits n; omega

#print axioms closed_width_even
#print axioms large_jump_two_periodic
#print axioms four_jump_alphabet

#print axioms directed_residues
#print axioms from_endpoints
end A087597.W125.UniformEdges
