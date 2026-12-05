prelude
import RamseyCoherenceEnergy

namespace Erdos77HadamardSwitch

open Erdos77TripleEnergy (total total_add total_scale total_congr total_constant total_single correlation total_le_constant)
open Erdos77InducedBias (cancel_pos)
open Erdos77WelchCells (phase)

/-- Actual loopless degrees on all n vertices; choosing z=n deletes no vertex. -/
def Balanced (n : Nat) (a : Nat → Nat → Bool) (f : Nat → Bool) (B : Int) : Prop :=
  ∀i, i<n → let d:=degree n n a f false i-degree n n a f true i; -B≤d ∧ d≤B

private theorem sign_values (b : Bool) : phase b=1 ∨ phase b= -1 := by cases b <;> simp [phase]

private theorem full_score_bounds {n : Nat} {a : Nat → Nat → Bool} {f : Nat → Bool} {B : Int}
    (balance : Balanced n a f B) (i : Nat) (hi : i<n) : -(B+1)≤score n a f i ∧ score n a f i≤B+1 := by
  let t (x : Nat):=phase ((f i ^^ f x) ^^ a i x)
  have factor (x : Nat) : phase (f i)*(phase (a i x)*phase (f x))=t x := by
    unfold t; cases f i <;> cases f x <;> cases a i x <;> rfl
  have q : total n t=signedDegree n n a f i+t i := by
    unfold signedDegree
    have pt (x : Nat) (hx : x<n) : t x=(if x=n ∨ x=i then 0 else t x)+(if i=x then t i else 0) := by
      by_cases h : x=i
      · subst x; simp
      · simp [Nat.ne_of_lt hx,h,Ne.symm h]
    have p:=total_congr pt
    rw [total_add,total_single,if_pos hi] at p
    exact p
  have full : phase (f i)*score n a f i=degree n n a f false i-degree n n a f true i+t i := by
    unfold score correlation
    rw [←total_scale,funext factor,q,degree_is_signed n n a f i hi (Nat.ne_of_lt hi)]
  have d:=balance i hi
  have t0 : t i=1 ∨ t i= -1 := sign_values _
  rcases sign_values (f i) with h|h <;> rw [h] at full <;> simp only [Int.one_mul,Int.neg_one_mul] at full <;> omega

private theorem square_cap {x B : Int} (lo : -B≤x) (hi : x≤B) (B0 : 0≤B) : x*x≤B*B := by
  have m (y : Int) (hy : 0≤y) (hb : y≤B) : y*y≤B*B :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hb hy) (Int.mul_le_mul_of_nonneg_left hb B0)
  by_cases h : 0≤x
  · exact m x h hi
  · simpa only [Int.neg_mul_neg] using m (-x) (by omega) (by omega)

/-- The relative switch class of size t in any graph of signed pair coherence
D obeys 4t(n+D−Dt)≤n(B+C+2)², where B,C bound the two actual degree biases. -/
theorem switch_distance_bound (n : Nat) (a : Nat → Nat → Bool) (f g : Nat → Bool) (e : Bool) (B C D : Int)
    (B0 : 0≤B) (C0 : 0≤C) (df : Balanced n a f B) (dg : Balanced n a g C)
    (coh : ∀x, x<n → ∀y, y<n → x≠y → -D≤gram n a x y ∧ gram n a x y≤D) :
    let t:=count n (fun x => f x ^^ g x) e
    4*(((n:Int)+D)*t-D*(t*t))≤(n:Int)*((B+C+2)*(B+C+2)) := by
  let h (x : Nat) : Int := if (f x ^^ g x)=e then 1 else 0
  let v (x : Nat) : Int := if (f x ^^ g x)=e then phase (f x) else 0
  let U := correlation n (fun i x => phase (a i x)) v
  let t:=total n h
  let M:=B+C+2
  have supp (x : Nat) (_ : x<n) : (h x=0 ∧ v x=0) ∨ (h x=1 ∧ (v x=1 ∨ v x= -1)) := by
    by_cases b : (f x ^^ g x)=e
    · refine Or.inr ⟨if_pos b,?_⟩
      rw [show v x=phase (f x) from if_pos b]; exact sign_values _
    · exact Or.inl ⟨if_neg b,if_neg b⟩
  have low:=support_energy n a D coh h v supp
  have coeff (p q d b : Bool) : 2*(phase d*(if (p ^^ q)=b then phase p else 0))=
      phase d*phase p+phase b*(phase d*phase q) := by cases p <;> cases q <;> cases d <;> cases b <;> rfl
  have point (i : Nat) : 2*U i=score n a f i+phase e*score n a g i := by
    have p:=congrArg (total n) (funext (fun x => coeff (f x) (g x) (a i x) e))
    rw [total_scale,total_add,total_scale] at p
    exact p
  have up (i : Nat) (hi : i<n) : 4*(U i*U i)≤M*M := by
    have lf:=full_score_bounds df i hi
    have lg:=full_score_bounds dg i hi
    have q:=point i
    have s : -M≤2*U i ∧ 2*U i≤M := by
      dsimp [M]; rcases sign_values e with r|r <;> rw [r] at q <;> simp only [Int.one_mul,Int.neg_one_mul] at q <;> omega
    have sq:=square_cap s.1 s.2 (by dsimp [M]; omega)
    rw [show 2*U i=U i+U i by omega,Int.add_mul,Int.mul_add] at sq
    omega
  have bound:=total_le_constant up
  rw [total_scale] at bound
  change ((n:Int)+D)*t≤total n (fun i => U i*U i)+D*(t*t) at low
  change 4*(((n:Int)+D)*t-D*(t*t))≤(n:Int)*(M*M)
  omega

/-- There is a gap in the possible distances. A relative switch with
2Dt≤n has size at most (B+C+2)²/2, independently of the order. -/
theorem switch_distance_gap (n : Nat) (hn : 0<n) (a : Nat → Nat → Bool) (f g : Nat → Bool) (e : Bool) (B C D : Int)
    (B0 : 0≤B) (C0 : 0≤C) (D0 : 0≤D) (df : Balanced n a f B) (dg : Balanced n a g C)
    (coh : ∀x, x<n → ∀y, y<n → x≠y → -D≤gram n a x y ∧ gram n a x y≤D) :
    let t:=count n (fun x => f x ^^ g x) e
    2*t≤(B+C+2)*(B+C+2) ∨ (n:Int)<2*(D*t) := by
  let t:=count n (fun x => f x ^^ g x) e
  have q:=switch_distance_bound n a f g e B C D B0 C0 df dg coh
  change 4*(((n:Int)+D)*t-D*(t*t))≤(n:Int)*((B+C+2)*(B+C+2)) at q
  by_cases h : (n:Int)<2*(D*t)
  · exact Or.inr h
  apply Or.inl
  have t0 : 0≤t := by
    have p:=Erdos77InducedBias.sum_mono (n:=n) (fun x _ => show (0:Int)≤(if (f x ^^ g x)=e then 1 else 0) by split <;> decide)
    rw [total_constant,Int.mul_zero] at p
    exact p
  have h' := Int.mul_le_mul_of_nonneg_right (show 2*(D*t)≤(n:Int) by omega) t0
  rw [Int.mul_assoc,Int.mul_assoc] at h'
  rw [Int.add_mul] at q
  have nonneg:=Int.mul_nonneg D0 t0
  apply cancel_pos (m:=(n:Int)) _ (by omega)
  change (n:Int)*(2*t)≤_
  rw [←Int.mul_assoc,Int.mul_comm (n:Int) 2,Int.mul_assoc]
  omega

end Erdos77HadamardSwitch

#print axioms Erdos77HadamardSwitch.switch_distance_bound
#print axioms Erdos77HadamardSwitch.switch_distance_gap
