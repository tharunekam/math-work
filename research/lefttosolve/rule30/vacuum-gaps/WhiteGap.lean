import WhiteProfile

namespace Rule30WhiteGap
open Rule30WhiteProfile

def correct (x : Nat → Int → Bool) := ∀t i,
  x (t+1) i=rule (x t (i-1)) (x t i) (x t (i+1))
def single (x : Nat → Int → Bool) := ∀i : Int, x 0 i=decide (i=0)

theorem first_on (f : Nat → Bool) (n : Nat) (h : f n=true) :
    ∃d, d≤n ∧ FrontState f d := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases he : ∃j<n, f j=true
    · obtain ⟨j,hj,hb⟩ := he
      obtain ⟨d,hd,hf⟩ := ih j hj hb
      exact ⟨d, by omega, hf⟩
    · refine ⟨n,Nat.le_refl n,?_,h⟩
      intro j hj
      cases hjb : f j
      · rfl
      · exact False.elim (he ⟨j,hj,hjb⟩)

theorem outside (x : Nat → Int → Bool) (u : correct x) (h : single x)
    (t : Nat) (i : Int) (hi : i < -(t:Int) ∨ (t:Int)<i) : x t i=false := by
  induction t generalizing i with
  | zero =>
    have ne : i≠0 := by omega
    rw [h i]
    simp [ne]
  | succ t ih =>
    rw [u,ih (i-1) (by omega),ih i (by omega),ih (i+1) (by omega)]
    rfl

theorem edges (x : Nat → Int → Bool) (u : correct x) (h : single x) (t : Nat) :
    x t (-(t:Int))=true ∧ x t (t:Int)=true := by
  induction t with
  | zero => have e := h 0; exact ⟨e,e⟩
  | succ t ih =>
    constructor
    · rw [u, outside x u h t _ (by omega),outside x u h t _ (by omega),
        show -((t+1:Nat):Int)+1= -(t:Int) by omega,ih.1]
      rfl
    · rw [u, show ((t+1:Nat):Int)-1=(t:Int) by omega,ih.2,
        outside x u h t _ (by omega),outside x u h t _ (by omega)]
      rfl

theorem left_inner (x : Nat → Int → Bool) (u : correct x) (h : single x) (t : Nat) :
    x (t+1) (-(t:Int))=true := by
  rw [u,outside x u h t _ (by omega),(edges x u h t).1]
  rfl

theorem right_inner (x : Nat → Int → Bool) (u : correct x) (h : single x) (t : Nat) :
    x t ((t:Int)-1)=decide (t%2=1) ∧ x t ((t:Int)-2)=decide (t%2=1) := by
  induction t with
  | zero => constructor <;> rw [h] <;> decide
  | succ t ih =>
    have e := (edges x u h t).2
    have upd₁ := u t (t:Int)
    rw [ih.1,e,outside x u h t _ (by omega)] at upd₁
    have upd₂ := u t ((t:Int)-1)
    rw [show (t:Int)-1-1=(t:Int)-2 by omega,show (t:Int)-1+1=(t:Int) by omega,
      ih.2,ih.1,e] at upd₂
    have p : xor (decide (t%2=1)) true = decide ((t+1)%2=1) := by
      by_cases hh : t%2=1
      · have hn : (t+1)%2≠1 := by omega
        simp [hh,hn]
      · have hn : (t+1)%2=1 := by omega
        simp [hh,hn]
    constructor
    · rw [show ((t+1:Nat):Int)-1=(t:Int) by omega, upd₁]
      exact p
    · rw [show ((t+1:Nat):Int)-2=(t:Int)-1 by omega,upd₂]
      simpa [rule] using p

/-- Condrey's upper bound evaluated at the support radius of a single-seed row. -/
theorem condrey_bound (x : Nat → Int → Bool) (u : correct x) (h : single x)
    (a n : Nat) (zeros : ∀k<n, x (a+k) 0=false) : n≤2*((a+1)/2)+1 := by
  by_cases hn : n=0
  · omega
  obtain ⟨d,hd,front⟩ := first_on (fun j : Nat => x a (j:Int)) a (edges x u h a).2
  have hdpos : 0<d := by
    by_cases e : d=0
    · subst d
      have b : x a 0=true := front.2
      have w : x a 0=false := zeros 0 (by omega)
      rw [b] at w
      contradiction
    · omega
  let m := 2*((a+1)/2)+1
  have above : a<m := by dsimp [m]; omega
  by_cases fits : n≤m
  · exact fits
  have forced := forced_initial x u hdpos front zeros m (by omega)
  have b : pattern d (m+1)=true := by
    have high : d<m := by omega
    have odd : m%2=1 := by dsimp [m]; omega
    simp [pattern,high,odd]
  rw [b,outside x u h a _ (by omega)] at forced
  contradiction

/-- For the actual single seed two always-black left-edge sites and the parity
of the first two inner right diagonals improve the general support-radius bound. -/
theorem single_seed_bound (x : Nat → Int → Bool) (u : correct x) (h : single x)
    (a n : Nat) (zeros : ∀k<n, x (a+k) 0=false) : n≤2*(a/2) := by
  by_cases hn : n=0
  · omega
  have z := zeros 0 (by omega)
  simp only [Nat.add_zero] at z
  have ha : 2≤a := by
    by_cases a0 : a=0
    · subst a
      have b : x 0 0=true := h 0
      rw [b] at z
      contradiction
    by_cases a1 : a=1
    · subst a
      have b : x 1 0=true := left_inner x u h 0
      rw [b] at z
      contradiction
    · omega
  obtain ⟨d,hd,fs⟩ := first_on (fun j : Nat => x a (j:Int)) a (edges x u h a).2
  have hdpos : 0<d := by
    by_cases e : d=0
    · subst d
      have b : x a 0=true := fs.2
      rw [b] at z
      contradiction
    · omega
  let m := 2*(a/2)
  have me : m%2=0 := by dsimp [m]; omega
  have ma : m=a ∨ m=a-1 := by dsimp [m]; omega
  have inner : x a (-((a-1:Nat):Int))=true := by
    have b := left_inner x u h (a-1)
    rwa [show a-1+1=a by omega] at b
  by_cases len : n≤m
  · exact len
  by_cases dm : d=m
  · by_cases even : m=a
    · have force := forced_initial x u hdpos fs zeros (a-1) (by omega)
      have np : pattern d ((a-1)+1)=false := by
        have lo : a-1<d := by omega
        simp [pattern,show a-1≠d by omega,show ¬d<a-1 by omega]
      rw [np,inner] at force
      contradiction
    · have odd : a%2=1 := by dsimp [m] at even; omega
      have black := (right_inner x u h a).2
      have eq : (a:Int)-2=((a-2:Nat):Int) := by omega
      rw [eq] at black
      have white := fs.1 (a-2) (by omega)
      change x a ((a-2:Nat):Int)=false at white
      simp [odd] at black
      exact False.elim (by rw [black] at white; contradiction)
  · have force := forced_initial x u hdpos fs zeros m (by omega)
    have p : pattern d (m+1)=false := by simp [pattern,show m≠d by omega,me]
    have b : x a (-(m:Int))=true := by
      rcases ma with eq | eq
      · rw [eq]; exact (edges x u h a).1
      · rw [eq]; exact inner
    rw [p,b] at force
    contradiction

end Rule30WhiteGap
#print axioms Rule30WhiteGap.edges
#print axioms Rule30WhiteGap.right_inner
#print axioms Rule30WhiteGap.condrey_bound
#print axioms Rule30WhiteGap.single_seed_bound
