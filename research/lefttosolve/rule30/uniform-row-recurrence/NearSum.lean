prelude
import NearArrivals
import CoreWindowCharging

namespace Rule30NearSum
open Rule30SharpFlipTransfer (Orbit Law bit)
open Rule30WhiteWall (arrival three_arrivals)
open Rule30WindowSum (total)

theorem prefix_le (f : Nat→Nat) (i n : Nat) (h : i≤n) : total f i≤total f n := by
  induction n with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    by_cases e : i=n+1
    · subst i;exact Nat.le_refl _
    · have last:=ih (by omega)
      change total f i≤total f n+f n
      omega

theorem monotone (f g : Nat→Nat) (n : Nat) (h : ∀i,i<n→f i≤g i) :
    total f n≤total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.add_le_add (ih (fun i hi=>h i (by omega))) (h n (by omega))

theorem distribute (f g : Nat→Nat) (n : Nat) :
    total (fun i=>f i+g i) n=total f n+total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih];omega

theorem scalar (c : Nat) (f : Nat→Nat) (n : Nat) :
    total (fun i=>c*f i) n=c*total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.mul_add]

private theorem zeros (n : Nat) : total (fun _=>0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [total,ih]

theorem exchange (f : Nat→Nat→Nat) (n m : Nat) :
    total (fun i=>total (f i) m) n=total (fun j=>total (fun i=>f i j) n) m := by
  induction n with
  | zero => exact (zeros m).symm
  | succ n ih => simp only [total,distribute,ih]

private theorem stride (b : Nat→Bool) (i m n : Nat) (bound : i+2*m<n)
    (hits : ∀j,j≤m→b (i+2*j)=true) : m+1≤total (fun k=>bit (b k)) n := by
  induction m generalizing n with
  | zero =>
    have last := hits 0 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero] at last
    have grow:=prefix_le (fun k=>bit (b k)) (i+1) n (by omega)
    rw [total,last] at grow
    change total (fun k=>bit (b k)) i+1≤_ at grow
    omega
  | succ m ih =>
    let k:=i+2*(m+1)
    have many:=ih k (by dsimp [k];omega) (fun j hj=>hits j (by omega))
    have grow:=prefix_le (fun k=>bit (b k)) (k+1) n (by dsimp [k];omega)
    have last:=hits (m+1) (Nat.le_refl _)
    change b k=true at last
    rw [total,last] at grow
    change total (fun k=>bit (b k)) k+1≤_ at grow
    omega

private theorem three (b : Nat → Bool) (n : Nat) :
    (1≤total (fun i=>bit (b i)) n → ∃i,i<n ∧ b i=true) ∧
    (2≤total (fun i=>bit (b i)) n → ∃i j,i<j ∧ j<n ∧ b i=true ∧ b j=true) ∧
    (3≤total (fun i=>bit (b i)) n → ∃i j k,i<j ∧ j<k ∧ k<n ∧ b i=true ∧ b j=true ∧ b k=true) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    obtain ⟨one,two,three'⟩:=ih
    cases h : b n with
    | false =>
      simp only [total,h,bit,ite_false,Nat.add_zero,Bool.false_eq_true]
      refine ⟨?_,?_,?_⟩
      · intro z; obtain ⟨i,hi,hb⟩:=one z;exact ⟨i,by omega,hb⟩
      · intro z; obtain ⟨i,j,a,c,u,v⟩:=two z;exact ⟨i,j,a,by omega,u,v⟩
      · intro z; obtain ⟨i,j,k,a,c,d,u,v,w⟩:=three' z;exact ⟨i,j,k,a,c,by omega,u,v,w⟩
    | true =>
      simp only [total,h,bit,ite_true]
      refine ⟨?_,?_,?_⟩
      · intro _;exact ⟨n,by omega,h⟩
      · intro z;change 2≤total (fun i=>bit (b i)) n+1 at z;obtain ⟨i,hi,u⟩:=one (by omega);exact ⟨i,n,hi,by omega,u,h⟩
      · intro z;change 3≤total (fun i=>bit (b i)) n+1 at z;obtain ⟨i,j,a,c,u,v⟩:=two (by omega);exact ⟨i,j,n,a,c,by omega,u,v,h⟩

/-- Count all specified near arrivals in an interval. Each arrival forces m+1
black sites of one parity in its forward window. No black site receives
more than two distinct charges. The upper census is in laboratory coordinates. -/
theorem near_sum (x : Orbit) (law : Law x) (a h m n : Nat) (w : Int) (P : Nat→Bool)
    (small : 12*m≤h)
    (spec : ∀i,i<n→P i=true→arrival x a h (w+(i:Int)) ∧
      ∀j,j≤m→x (a+h) (w+1+((i+2*j:Nat):Int))=true) :
    (m+1)*total (fun i=>bit (P i)) n ≤
      2*total (fun k:Nat=>bit (x (a+h) (w+1+(k:Int)))) (n+2*m) := by
  let N:=n+2*m
  let B:=fun k : Nat=>x (a+h) (w+1+(k:Int))
  let edge:=fun i k : Nat=>P i && decide (i≤k ∧ k≤i+2*m) && B k
  let W:=fun i k : Nat=>bit (edge i k)
  have row (i : Nat) (hi : i<n) : (m+1)*bit (P i)≤total (W i) N := by
    cases p : P i with
    | false => simp [bit]
    | true =>
      simp only [bit,ite_true,Nat.mul_one]
      apply stride (edge i) i m N (by dsimp [N];omega)
      intro j hj
      have hit:= (spec i hi p).2 j hj
      have ok : i≤i+2*j ∧ i+2*j≤i+2*m := by omega
      have hb : B (i+2*j)=true := hit
      simp only [edge,p,decide_eq_true ok,Bool.true_and,hb]
  have col (k : Nat) : total (fun i=>W i k) n≤2*bit (B k) := by
    cases b : B k with
    | false => simp [W,edge,b,bit,zeros]
    | true =>
      simp only [bit,ite_true,Nat.mul_one]
      by_cases good : total (fun i=>W i k) n≤2
      · exact good
      obtain ⟨i,j,l,ij,jl,ln,ei,ej,el⟩:=(three (fun i=>edge i k) n).2.2
        (show 3≤total (fun i=>W i k) n by omega)
      have decode (u : Nat) (yes : edge u k=true) : P u=true ∧ u≤k ∧ k≤u+2*m := by
        simpa [edge,b] using yes
      obtain ⟨pi,_,ki⟩:=decode i ei
      obtain ⟨pj,_,_⟩:=decode j ej
      obtain ⟨pl,lk,_⟩:=decode l el
      have left:=(spec i (by omega) pi).1.1
      have mid:=(spec j (by omega) pj).1.2
      have right:=(spec l ln pl).1
      have dj : w+(i:Int)+((j-i:Nat):Int)=w+(j:Int) := by omega
      have dl : w+(i:Int)+((l-i:Nat):Int)=w+(l:Int) := by omega
      have far:=three_arrivals x law a h (l-i) (j-i) (w+(i:Int)) left
        (by simpa only [dl] using right) (by omega) (by simpa only [dj] using mid)
      omega
  have rows:=monotone _ _ n row
  rw [scalar,exchange] at rows
  have cols:=monotone _ _ N (fun k _=>col k)
  rw [scalar] at cols
  exact Nat.le_trans rows cols

end Rule30NearSum
#print axioms Rule30NearSum.near_sum
